// Copyright Gary Guo.
//
// SPDX-License-Identifier: MIT OR Apache-2.0

#![feature(rustc_private)]
#![feature(deref_patterns)]
#![feature(try_blocks)]
// Used in monomorphize collector
#![feature(impl_trait_in_assoc_type)]
// Used in symbol.rs
#![feature(macro_metavar_expr)]
#![feature(unsize)]
// Used in `declare_tool_lint!` macro
#![feature(default_field_values)]
// Used by source_map.rs
#![feature(normalize_lexically)]
#![warn(rustc::internal)]

#[macro_use]
extern crate rustc_macros;
#[macro_use]
extern crate rustc_span;
#[macro_use]
extern crate tracing;

extern crate getopts;
extern crate itertools;
extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_codegen_ssa;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_errors;
extern crate rustc_fs_util;
extern crate rustc_hir;
extern crate rustc_incremental;
extern crate rustc_index;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_lint;
extern crate rustc_log;
extern crate rustc_metadata;
extern crate rustc_middle;
extern crate rustc_mir_dataflow;
extern crate rustc_mir_transform;
extern crate rustc_monomorphize;
extern crate rustc_parse;
extern crate rustc_serialize;
extern crate rustc_session;
extern crate rustc_structures;
extern crate rustc_target;
extern crate rustc_trait_selection;
extern crate shlex;
extern crate tempfile;
extern crate thiserror;

// Override the C allocator in the same way that the `rustc` binary would do.
rustc_driver::override_c_allocator_in_binary!();

use rustc_driver::Callbacks;
use rustc_hir::def_id::LocalDefId;
use rustc_interface::interface::Config;
use rustc_middle::mir::Body;
use rustc_middle::ty::TyCtxt;
use rustc_session::EarlyDiagCtxt;
use rustc_session::config::DebugInfo;
use rustc_session::output::{ErrorOutputType, OutputType};

use crate::ctxt::AnalysisCtxt;

#[macro_use]
mod ctxt;

mod atomic_context;
mod attribute;
mod binary_analysis;
mod diagnostic;
mod diagnostic_items;
mod driver;
mod hir_lints;
mod infallible_allocation;
mod lattice;
mod mir;
mod monomorphize_collector;
mod options;
mod preempt_count;
mod serde;
mod source_map;
mod symbol;
mod util;
mod utils;

struct MyCallbacks {
    options: Option<options::Options>,
}

impl Callbacks for MyCallbacks {
    fn config(&mut self, config: &mut Config) {
        match config.opts.debuginfo {
            DebugInfo::LineDirectivesOnly | DebugInfo::LineTablesOnly => {
                // If we only have line tables, then we cannot reliable reconstruct call graphs from DWARF,
                // as the DWARF info lacks the linkage name attributes, so we do not know the generics info
                // on functions.
                let early_dcx = EarlyDiagCtxt::new(ErrorOutputType::default());
                early_dcx.early_warn("klint does not work with `-C debuginfo=line-tables-only`. Use `-C debuginfo=limited` instead.");
            }
            _ => (),
        }

        config.extra_symbols = crate::symbol::EXTRA_SYMBOLS.to_owned();

        // Allow the code being compiled to be able to detect if klint is used (should be used with
        // caution, as in most cases code should behave the same regardless klint's presence!).
        config.crate_cfg.push("klint".to_owned());

        if self.options.as_ref().unwrap().source_map {
            // track_state is the earliest hook point after a session is built.
            let original = config.track_state.take();
            config.track_state = Some(Box::new(move |sess| {
                if let Some(original) = original {
                    original(sess);
                }
                source_map::install_emitter(sess);
            }));
        }

        config.override_queries = Some(|_, provider| {
            // Calling `optimized_mir` will steal the result of query `mir_drops_elaborated_and_const_checked`,
            // so hijack `optimized_mir` to run `analysis_mir` first.
            let original = provider.queries.optimized_mir;
            provider.queries.optimized_mir = trampoline!(
                fn(TyCtxt<'_>, LocalDefId) -> &Body<'_> => move |tcx, local_def_id| {
                    let def_id = local_def_id.to_def_id();
                    // Skip `analysis_mir` call if this is a constructor, since it will be delegated back to
                    // `optimized_mir` for building ADT constructor shim.
                    if !tcx.is_constructor(def_id) {
                        let cx = crate::driver::cx::<MyCallbacks>(tcx);
                        let _ = cx.analysis_mir(def_id);
                    }

                    original(tcx, local_def_id)
                }
            );
        });
        config.register_lints = Some(Box::new(move |_, lint_store| {
            lint_store.register_lints(&[
                infallible_allocation::INFALLIBLE_ALLOCATION,
                atomic_context::ATOMIC_CONTEXT,
                binary_analysis::stack_size::STACK_FRAME_TOO_LARGE,
                hir_lints::c_str_literal::C_STR_LITERAL,
                hir_lints::not_using_prelude::NOT_USING_PRELUDE,
                hir_lints::not_using_prelude::NOT_USING_PRELUDE_IN_PATH,
            ]);

            lint_store.register_late_lint_pass(Box::new(|tcx| {
                Box::new(hir_lints::c_str_literal::CStrLiteralLint {
                    cx: driver::cx::<MyCallbacks>(tcx),
                })
            }));

            lint_store.register_late_lint_pass(Box::new(|tcx| {
                Box::new(hir_lints::not_using_prelude::NotUsingPrelude {
                    cx: driver::cx::<MyCallbacks>(tcx),
                })
            }));

            // lint_store
            //     .register_late_lint_pass(Box::new(|_| Box::new(infallible_allocation::InfallibleAllocation)));
            lint_store.register_late_lint_pass(Box::new(|tcx| {
                Box::new(atomic_context::AtomicContext {
                    cx: driver::cx::<MyCallbacks>(tcx),
                })
            }));
        }));
    }

    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        let cx = driver::cx::<MyCallbacks>(tcx);

        // Ensure this query is run at least once, even without diagnostics emission, to
        // catch duplicate item errors.
        let _ = cx.klint_all_diagnostic_items();

        rustc_driver::Compilation::Continue
    }
}

impl driver::CallbacksExt for MyCallbacks {
    type ExtCtxt<'tcx> = AnalysisCtxt<'tcx>;

    fn ext_cx<'tcx>(&mut self, tcx: TyCtxt<'tcx>) -> Self::ExtCtxt<'tcx> {
        AnalysisCtxt::new(tcx, self.options.take().unwrap())
    }

    fn after_codegen<'tcx>(&mut self, cx: &'tcx AnalysisCtxt<'tcx>) {
        // If compilation fails, do not attempt to perform binary analysis, as
        // binary might not have been generated.
        if cx.dcx().has_errors().is_some() {
            return;
        }

        let outputs = cx.output_filenames(());
        if outputs.outputs.contains_key(&OutputType::Object) {
            let file = outputs.path(OutputType::Object);
            // We cannot retrieve object back from stdout.
            if file.is_stdout() {
                return;
            }
            binary_analysis::binary_analysis(cx, file.as_path());
        }
    }
}

fn main() {
    let early_dcx = EarlyDiagCtxt::new(ErrorOutputType::default());
    rustc_driver::init_logger(&early_dcx, rustc_log::LoggerConfig::from_env("KLINT_LOG"));
    let args: Vec<_> = std::env::args().collect();

    let options = options::parse(&early_dcx);
    driver::run_compiler(
        &args,
        MyCallbacks {
            options: Some(options),
        },
    );
}
