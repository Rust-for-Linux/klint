//! Contains hacks that changes the flow of compiler.

use std::any::Any;
use std::sync::{Arc, LazyLock, Mutex};

use rustc_codegen_ssa::traits::CodegenBackend;
use rustc_codegen_ssa::{CompiledModules, CrateInfo, TargetConfig};
use rustc_data_structures::flock::LockedDir;
use rustc_data_structures::fx::FxHashMap;
use rustc_data_structures::steal::Steal;
use rustc_data_structures::sync::{DynSend, DynSync};
use rustc_data_structures::temp_dir::MaybeTempDir;
use rustc_driver::{Callbacks, Compilation};
use rustc_fs_util::TempDirBuilder;
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_interface::Config;
use rustc_interface::interface::Compiler;
use rustc_metadata::EncodedMetadata;
use rustc_metadata::creader::MetadataLoaderDyn;
use rustc_middle::dep_graph::{IncrCompSession, WorkProductMap};
use rustc_middle::middle::resolve::{ResolverAstLowering, ResolverGlobalCtxt};
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;
use rustc_session::config::{OutputFilenames, PrintRequest};
use rustc_session::output::OutputType;
use rustc_session::{CodegenBackendInit, EarlyDiagCtxt, EarlySession, Session};

pub trait CallbacksExt: Callbacks + Send + 'static {
    type ExtCtxt<'tcx>: DynSend + DynSync;

    /// Create a new context that extends `TyCtxt`.
    fn ext_cx<'tcx>(&mut self, _tcx: TyCtxt<'tcx>) -> Self::ExtCtxt<'tcx>;

    fn after_codegen<'tcx>(&mut self, _cx: &'tcx Self::ExtCtxt<'tcx>) {}
}

/// Mapping from `TyCtxt<'tcx>` to `Ctxt<'tcx>`.
static TCX_EXT_MAP: LazyLock<Mutex<FxHashMap<usize, Box<dyn Any + Send + Sync>>>> =
    LazyLock::new(|| Mutex::new(FxHashMap::default()));

struct CallbackWrapper<C> {
    callback: Arc<Mutex<C>>,
}

impl<C: CallbacksExt> CallbackWrapper<C> {
    fn enter_cx(&self, tcx: TyCtxt<'_>) {
        let mut callback = self.callback.lock().unwrap();

        // This is the first opportunity that we've got a `tcx`.
        // Register the extension here.
        let cx = Box::new(callback.ext_cx(tcx));

        // SAFETY: this is a lifetime extension needed to store it into our hashmap.
        // This can be obtained by `cx` function below, which would give it a lifetime of `'tcx`.
        //
        // We use a hook to destroy this before `TyCtxt<'tcx>` is gone in `codegen_crate`. That is
        // the very last function to execute before `TyCtxt::finish` (assuming that no providers hook into it...)
        let cx_lifetime_ext: Box<C::ExtCtxt<'static>> = unsafe { std::mem::transmute(cx) };
        let cx_dyn: Box<dyn Any> = cx_lifetime_ext;
        // SAFETY: horrible trick to make this actually `Sync`. However this will not actually be used
        // in another thread unless `TyCtxt` is `Sync` and `DynSync` is indeed `Sync`.
        let cx_sync: Box<dyn Any + Send + Sync> = unsafe { std::mem::transmute(cx_dyn) };
        let tcx_addr = *tcx as *const _ as usize;
        TCX_EXT_MAP.lock().unwrap().insert(tcx_addr, cx_sync);
    }
}

impl<C: CallbacksExt> Callbacks for CallbackWrapper<C> {
    fn config(&mut self, config: &mut Config) {
        self.callback.lock().unwrap().config(config);

        let make_codegen_backend = config.make_codegen_backend.take().unwrap_or_else(|| {
            Box::new(|sess| {
                let early_dcx = EarlyDiagCtxt::new(sess.opts.error_format);
                rustc_interface::util::get_codegen_backend(
                    &early_dcx,
                    &sess.opts.sysroot,
                    sess.opts.unstable_opts.codegen_backend.as_deref(),
                    &sess.target,
                )
            })
        });

        // By default, Rust starts codegen with a TyCtxt, but then leaves `TyCtxt` and join
        // codegen. This is useful to reduce memory consumption while building, but also means that
        // we will no longer have access to `TyCtxt` when we want to lint based on the generated
        // binary. We therefore hook the backend so that the whole process is done with `TyCtxt`
        // still present.
        let callback_clone = self.callback.clone();
        config.make_codegen_backend = Some(Box::new(|sess| {
            let codegen_backend = make_codegen_backend(sess);
            Box::new(BackendWrapper {
                backend: codegen_backend,
                callback: callback_clone,
            })
        }));

        let original = config.override_queries.take();
        let callback_clone = self.callback.clone();
        config.override_queries = Some(
            crate::trampoline!(fn(&Session, &mut Providers) => move |sess, provider| {
                if let Some(orig) = original {
                    orig(sess, provider);
                }

                let resolver_for_lowering_raw_orig = provider.queries.resolver_for_lowering_raw;
                let callback_clone = callback_clone.clone();
                provider.queries.resolver_for_lowering_raw = crate::trampoline!(
                    for<'tcx> fn(TyCtxt<'tcx>, ()) -> (
                        &'tcx Steal<ResolverAstLowering<'tcx>>,
                        &'tcx Steal<rustc_ast::Crate>,
                        &'tcx ResolverGlobalCtxt,
                    ) => move |tcx, ()| {
                        (CallbackWrapper {
                            callback: callback_clone.clone(),
                        })
                        .enter_cx(tcx);
                        resolver_for_lowering_raw_orig(tcx, ())
                    }
                );
            }),
        );
    }

    fn after_crate_root_parsing(
        &mut self,
        compiler: &Compiler,
        krate: &mut rustc_ast::Crate,
    ) -> Compilation {
        self.callback
            .lock()
            .unwrap()
            .after_crate_root_parsing(compiler, krate)
    }

    fn after_expansion<'tcx>(&mut self, compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        self.callback.lock().unwrap().after_expansion(compiler, tcx)
    }

    fn after_analysis<'tcx>(&mut self, compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let ret = self.callback.lock().unwrap().after_analysis(compiler, tcx);

        if tcx.sess.opts.unstable_opts.no_codegen || !tcx.sess.opts.output_types.should_codegen() {
            // Normally we destory `cx` in `codegen_crate`. However when codegen is not happening,
            // that will not be invoked, and this is our last change to do cleanups.
            let tcx_addr = *tcx as *const _ as usize;
            let cx = TCX_EXT_MAP.lock().unwrap().remove(&tcx_addr).unwrap();
            assert!(cx.is::<C::ExtCtxt<'static>>());
            // SAFETY: we just check the (type-erased) type matches.
            drop(unsafe { Box::from_raw(Box::into_raw(cx) as *mut C::ExtCtxt<'tcx>) });
        }

        ret
    }
}

pub struct BackendWrapper<C> {
    backend: Box<dyn CodegenBackend>,
    callback: Arc<Mutex<C>>,
}

impl<C: CallbacksExt> CodegenBackend for BackendWrapper<C> {
    fn name(&self) -> &'static str {
        self.backend.name()
    }

    fn target_cpu(&self, sess: &Session) -> String {
        self.backend.target_cpu(sess)
    }

    fn codegen_crate<'tcx>(&self, tcx: TyCtxt<'tcx>) -> Box<dyn Any> {
        let ongoing_codegen = self.backend.codegen_crate(tcx);
        let outputs = tcx.output_filenames(());

        // HACK: ZFS contains a bug that if std::fs::copy overwrites an existing file,
        // the data read back might be corrupted. Workaround this by removing the file beforehand.
        // https://github.com/openzfs/zfs/issues/18412
        // Remove once the fix has landed in all supported releases of ZFS.
        if outputs.outputs.contains_key(&OutputType::Object) {
            let file = outputs.path(OutputType::Object);
            if !file.is_stdout() {
                _ = std::fs::remove_file(file.as_path());
            }
        }

        let (maybe_pending_lto, incr) = if ongoing_codegen.is::<CompiledModules>() {
            (ongoing_codegen, None)
        } else {
            // `tcx.incr_comp_session` only provides a shared reference, while `join_codegen`
            // requires `&mut IncrCompSession` to record produced work products. Create a temporary
            // session in a subdirectory of `new_session_directory` and move its outputs over in
            // `join_codegen` where `&mut IncrCompSession` is available.
            let mut temp_dir_guard = None;
            let mut temp_incr_session = tcx.incr_comp_session.map(|incr_comp_session| {
                let tmp_dir = MaybeTempDir::new(
                    TempDirBuilder::new()
                        .prefix(".klint-tmp")
                        .tempdir_in(&*incr_comp_session.new_session_directory)
                        .unwrap(),
                    false,
                );
                let tmp_path = tmp_dir.as_ref().to_path_buf();

                let old_dir = incr_comp_session
                    .old_session_directory
                    .as_ref()
                    .map(|old_dir| {
                        LockedDir::try_lock(
                            old_dir.to_path_buf(),
                            &tmp_path.join(".old.lock"),
                            true,
                            false,
                        )
                        .unwrap()
                    });
                let new_dir =
                    LockedDir::try_lock(tmp_path.clone(), &tmp_path.join(".new.lock"), true, true)
                        .unwrap();

                temp_dir_guard = Some(tmp_dir);
                IncrCompSession::new(old_dir, new_dir)
            });

            let maybe_pending_lto =
                self.backend
                    .join_codegen(ongoing_codegen, tcx.sess, temp_incr_session.as_mut());

            let incr = temp_incr_session.map(|mut session| {
                let work_products = std::mem::take(&mut session.new_work_products);
                drop(session);
                let tmp_dir = temp_dir_guard.take().unwrap();
                // Clean up the lock files early, so they don't get moved in join_codegen.
                let _ = std::fs::remove_file(tmp_dir.as_ref().join(".old.lock"));
                let _ = std::fs::remove_file(tmp_dir.as_ref().join(".new.lock"));
                (tmp_dir, work_products)
            });

            (maybe_pending_lto, incr)
        };

        // See `maybe_perform_lto` pass of `compiler/rustc_interface/src/queries.rs`.
        let cg = match maybe_pending_lto.downcast::<CompiledModules>() {
            Ok(compiled_modules) => *compiled_modules,
            Err(pending_lto) => {
                let crate_info = CrateInfo::new(tcx, self.backend.target_cpu(tcx.sess));
                let mut lto_incr_comp_session = tcx.sess.opts.incremental.is_some().then(|| {
                    rustc_incremental::prepare_session_directory(
                        tcx.sess,
                        crate_info.local_crate_name,
                        tcx.stable_crate_id(LOCAL_CRATE),
                        "lto",
                    )
                });

                let compiled_modules = self.backend.perform_lto(
                    pending_lto,
                    tcx.sess,
                    lto_incr_comp_session.as_mut(),
                    &crate_info,
                );

                if let Some(lto_incr_comp_session) = lto_incr_comp_session {
                    rustc_incremental::finalize_session_directory(tcx.sess, lto_incr_comp_session);
                }

                compiled_modules
            }
        };

        self.callback.lock().unwrap().after_codegen(cx::<C>(tcx));

        // `tcx` is going to destroyed. Let's get back the copy.
        let tcx_addr = *tcx as *const _ as usize;
        let cx = TCX_EXT_MAP.lock().unwrap().remove(&tcx_addr).unwrap();
        assert!(cx.is::<C::ExtCtxt<'static>>());
        // SAFETY: we just check the (type-erased) type matches.
        drop(unsafe { Box::from_raw(Box::into_raw(cx) as *mut C::ExtCtxt<'tcx>) });

        match incr {
            Some((tmp_dir, work_products)) => Box::new((cg, tmp_dir, work_products)),
            None => Box::new(cg),
        }
    }

    fn join_codegen(
        &self,
        ongoing_codegen: Box<dyn Any>,
        _sess: &Session,
        incr_comp_session: Option<&mut IncrCompSession>,
    ) -> Box<dyn Any> {
        let (cg, tmp_dir, work_products): (CompiledModules, MaybeTempDir, WorkProductMap) =
            *ongoing_codegen.downcast().unwrap();
        let incr_comp_session = incr_comp_session.unwrap();
        for entry in std::fs::read_dir(&tmp_dir).unwrap() {
            let entry = entry.unwrap();
            let dest = incr_comp_session
                .new_session_directory
                .join(entry.file_name());
            std::fs::rename(entry.path(), dest).unwrap();
        }
        assert!(incr_comp_session.new_work_products.is_empty());
        incr_comp_session.new_work_products = work_products;
        drop(tmp_dir);
        Box::new(cg)
    }

    fn perform_lto(
        &self,
        _pending_lto: Box<dyn Any>,
        _sess: &Session,
        _incr_comp_session: Option<&mut IncrCompSession>,
        _crate_info: &CrateInfo,
    ) -> CompiledModules {
        unreachable!("Linker::link should skip perform_lto for CompiledModules")
    }

    fn init(&mut self, sess: &EarlySession) -> (CodegenBackendInit, TargetConfig) {
        self.backend.init(sess)
    }

    fn print(&self, req: &PrintRequest, out: &mut String, sess: &Session) {
        self.backend.print(req, out, sess)
    }

    fn print_passes(&self) {
        self.backend.print_passes()
    }

    fn print_version(&self) {
        self.backend.print_version()
    }

    fn metadata_loader(&self) -> Box<MetadataLoaderDyn> {
        self.backend.metadata_loader()
    }

    fn provide(&self, providers: &mut Providers) {
        self.backend.provide(providers)
    }

    fn link(
        &self,
        sess: &Session,
        compiled_modules: CompiledModules,
        crate_info: CrateInfo,
        metadata: EncodedMetadata,
        outputs: &OutputFilenames,
    ) {
        self.backend
            .link(sess, compiled_modules, crate_info, metadata, outputs)
    }
}

pub fn run_compiler<C: CallbacksExt>(at_args: &[String], callback: C) {
    rustc_driver::compiler_entrypoint(
        at_args,
        &mut CallbackWrapper {
            callback: Arc::new(Mutex::new(callback)),
        },
    );
}

/// Obtain an extended context from `TyCtxt`.
pub fn cx<'tcx, C: CallbacksExt>(tcx: TyCtxt<'tcx>) -> &'tcx C::ExtCtxt<'tcx> {
    let tcx_addr = *tcx as *const _ as usize;
    let guard = TCX_EXT_MAP.lock().unwrap();
    let cx = guard.get(&tcx_addr).unwrap();
    assert!(cx.is::<C::ExtCtxt<'static>>());
    // SAFETY: we have checked that the type actually matches.
    unsafe { &*(&raw const **cx as *const C::ExtCtxt<'tcx>) }
}
