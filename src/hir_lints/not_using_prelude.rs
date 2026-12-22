use std::sync::Arc;

use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def::{DefKind, Namespace, Res};
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE};
use rustc_hir::{HirId, Item, ItemKind, Node, Path, StmtKind, UseKind, UseTree};
use rustc_lint::{LateContext, LateLintPass, LintContext, declare_tool_lint, impl_lint_pass};
use rustc_middle::middle::resolve::ModChild;
use rustc_middle::ty::TyCtxt;
use rustc_span::{Symbol, sym};

use crate::ctxt::AnalysisCtxt;

declare_tool_lint! {
    /// The `not_using_prelude` lint detects when an item is available via prelude,
    /// but is imported from other paths instead.
    pub klint::NOT_USING_PRELUDE,
    Warn,
    "item available via prelude but imported elsewhere"
}

declare_tool_lint! {
    /// The `not_using_prelude` lint detects when an item is available via prelude,
    /// but is used via another path instead.
    pub klint::NOT_USING_PRELUDE_IN_PATH,
    Allow,
    "item available via prelude but accessed via another path"
}

pub struct NotUsingPrelude<'tcx> {
    pub cx: &'tcx AnalysisCtxt<'tcx>,
}

impl_lint_pass!(NotUsingPrelude<'_> => [NOT_USING_PRELUDE, NOT_USING_PRELUDE_IN_PATH]);

#[derive(Diagnostic)]
#[diag("this item is available via prelude")]
#[help("import with `{$crate_name}::prelude::*` instead")]
struct NotUsingPreludeInImport {
    pub crate_name: Symbol,
}

#[derive(Diagnostic)]
#[diag("this item is available via prelude")]
#[help("consider importing `{$crate_name}::prelude::*`")]
struct NotUsingPreludeInPath {
    pub crate_name: Symbol,
}

enum ResolutionKind {
    Single(Res),
    Glob(Vec<Res>),
}

impl ResolutionKind {
    fn as_single(self) -> Option<Res> {
        match self {
            ResolutionKind::Single(res) => Some(res),
            ResolutionKind::Glob(items) => {
                let mut items = items.into_iter();
                let first = items.next()?;
                items.all(|res| res == first).then_some(first)
            }
        }
    }
}

/// Try resolving a name in a specific namespace from a use tree.
///
/// `from` dictates the visibility used to perform such resolution.
fn resolve_import(
    tcx: TyCtxt<'_>,
    tree: &UseTree<'_>,
    ns: Namespace,
    name: Symbol,
    from: DefId,
) -> Option<ResolutionKind> {
    match tree.kind {
        UseKind::Single(ident) if ident.name == name => {
            Some(ResolutionKind::Single(tree.prefix.res[ns]?))
        }
        UseKind::Single(_) => None,

        UseKind::Nested { items } => {
            let mut glob = Vec::new();
            for (tree, _, _) in items {
                match resolve_import(tcx, tree, ns, name, from) {
                    Some(res @ ResolutionKind::Single(_)) => return Some(res),
                    Some(ResolutionKind::Glob(g)) => glob.extend(g),
                    None => (),
                }
            }
            if glob.is_empty() {
                None
            } else {
                Some(ResolutionKind::Glob(glob))
            }
        }
        UseKind::Glob => {
            let res = tree.prefix.res[Namespace::TypeNS]?;
            let Res::Def(_, target) = res else {
                return None;
            };

            let mut glob = Vec::new();
            for child in module_bindings(tcx, target) {
                if child.ident.name == name
                    && child.res.ns() == Some(ns)
                    && child.vis.is_accessible_from(from, tcx)
                {
                    glob.push(child.res.map_id(|x| x));
                }
            }

            if glob.is_empty() {
                None
            } else {
                Some(ResolutionKind::Glob(glob))
            }
        }
    }
}

/// Try resolving a name in a HIR node.
fn resolve_in_hir(
    tcx: TyCtxt<'_>,
    hir_id: HirId,
    ns: Namespace,
    name: Symbol,
) -> Option<ResolutionKind> {
    for hir_id in tcx.hir_parent_id_iter(hir_id) {
        match tcx.hir_node(hir_id) {
            Node::Item(Item {
                kind: ItemKind::Mod(..),
                ..
            })
            | Node::Crate(_) => {
                let mut glob = Vec::new();

                for child in module_bindings(tcx, hir_id.owner.def_id.to_def_id()) {
                    if child.ident.name == name && child.res.ns() == Some(ns) {
                        glob.push(child.res.map_id(|x| x));
                    }
                }

                if !glob.is_empty() {
                    // At this point only the distinct resolutions matter, not their origin.
                    return Some(ResolutionKind::Glob(glob));
                }

                // Do not further recurse to parents as module does not inherit scope from its
                // parent.
                break;
            }

            Node::Block(block) => {
                let mut glob = Vec::new();
                for stmt in block.stmts {
                    let StmtKind::Item(item_id) = stmt.kind else {
                        continue;
                    };
                    let item = tcx.hir_item(item_id);

                    if let ItemKind::Use(tree) = &item.kind {
                        match resolve_import(
                            tcx,
                            tree,
                            ns,
                            name,
                            tcx.parent_module(block.hir_id).to_def_id(),
                        ) {
                            Some(ResolutionKind::Single(res)) => {
                                return Some(ResolutionKind::Single(res));
                            }
                            Some(ResolutionKind::Glob(g)) => glob.extend(g),
                            None => (),
                        }
                    } else if item.kind.ident().is_some_and(|ident| ident.name == name) {
                        let def_id = item.owner_id.to_def_id();

                        if tcx.def_kind(def_id).ns() == Some(ns) {
                            return Some(ResolutionKind::Single(Res::Def(
                                tcx.def_kind(def_id),
                                def_id,
                            )));
                        }

                        // Struct definiton can create constructor which lives in value namespace
                        // while the type itself is in type namespace.
                        if ns == Namespace::ValueNS
                            && let ItemKind::Struct(_, _, data) = &item.kind
                            && let Some(ctor_def_id) = data.ctor_def_id()
                        {
                            return Some(ResolutionKind::Single(Res::Def(
                                tcx.def_kind(ctor_def_id),
                                ctor_def_id.to_def_id(),
                            )));
                        }
                    }
                }

                if !glob.is_empty() {
                    return Some(ResolutionKind::Glob(glob));
                }
            }
            _ => (),
        }
    }

    None
}

fn module_bindings(tcx: TyCtxt<'_>, target: DefId) -> impl Iterator<Item = &ModChild> {
    let (children, ambiguous) = if let Some(local) = target.as_local() {
        (
            tcx.module_children_local(local),
            tcx.resolutions(())
                .ambig_module_children
                .get(&local)
                .map_or_default(Vec::as_slice),
        )
    } else {
        (tcx.module_children(target), &[][..])
    };
    children.iter().chain(
        ambiguous
            .iter()
            .flat_map(|child| [&child.main, &child.second]),
    )
}

impl<'tcx> NotUsingPrelude<'tcx> {
    fn should_supress_lint(&self) -> bool {
        // Ad-hoc lint suppression based on crate name.
        // This is to ensure that doctest for kernel crate does not need to use `kernel::prelude`.
        self.cx.crate_name(LOCAL_CRATE).as_str().contains("doctest")
    }

    fn check_use_tree(&self, cx: &LateContext<'tcx>, tree: &UseTree<'tcx>) {
        let import_name = match tree.kind {
            UseKind::Single(import_name) => import_name,
            UseKind::Glob => return,
            UseKind::Nested { items } => {
                for (tree, _, _) in items {
                    self.check_use_tree(cx, tree);
                }
                return;
            }
        };

        // Manual prelude import. This is possible the user trying to solve conflicts or performing a rename.
        if tree
            .prefix
            .segments
            .iter()
            .any(|x| x.ident.name == sym::prelude)
        {
            return;
        }

        // If the import is renamed, that is likely intentional.
        if tree.prefix.segments.last().unwrap().ident != import_name {
            return;
        }

        let prelude = self.cx.prelude_def_ids();
        // A `use` may bring in things from multiple namespaces. To avoid false positives, we
        // only issue warnings if *all* items imported such way are already available through prelude.
        if !tree
            .prefix
            .res
            .present_items()
            .all(|x| x.opt_def_id().is_some_and(|x| prelude.contains_key(&x)))
        {
            return;
        }

        let imported_def_id = tree.prefix.res.present_items().next().unwrap().def_id();
        let &(cnum, _) = prelude[&imported_def_id].last().unwrap();
        let crate_name = self.cx.crate_name(cnum);

        if !self.should_supress_lint() {
            cx.emit_span_lint(
                NOT_USING_PRELUDE,
                import_name.span,
                NotUsingPreludeInImport { crate_name },
            );
        }
    }
}

impl<'tcx> LateLintPass<'tcx> for NotUsingPrelude<'tcx> {
    fn check_item(&mut self, cx: &LateContext<'tcx>, item: &'tcx Item<'tcx>) {
        let ItemKind::Use(tree) = &item.kind else {
            return;
        };

        self.check_use_tree(cx, tree);
    }

    fn check_path(&mut self, cx: &LateContext<'tcx>, path: &Path<'tcx>, id: HirId) {
        let [prefix @ .., _] = path.segments else {
            return;
        };

        if prefix.is_empty()
            // Skip over macro expansions which should use full path and not prelude.
            || path.span.from_expansion()
            // Imports are checked as by `check_item`.
            || cx.tcx.def_kind(id.owner) == DefKind::Use
        {
            return;
        }

        let (Some(def_id), Some(ns)) = (path.res.opt_def_id(), path.res.ns()) else {
            return;
        };
        let prelude = self.cx.prelude_def_ids();
        let Some(entries) = prelude.get(&def_id) else {
            return;
        };
        let Some(&(cnum, _)) = entries.iter().rev().find(|&&(_, name)| {
            resolve_in_hir(cx.tcx, id, ns, name)
                .is_none_or(|res| res.as_single().is_some_and(|res| res.def_id() == def_id))
        }) else {
            return;
        };

        if !self.should_supress_lint() {
            cx.emit_span_lint(
                NOT_USING_PRELUDE_IN_PATH,
                path.span,
                NotUsingPreludeInPath {
                    crate_name: self.cx.crate_name(cnum),
                },
            );
        }
    }
}

memoize!(
    /// Collect prelude items with the names under which they are exported.
    pub fn prelude_def_ids<'tcx>(
        cx: &AnalysisCtxt<'tcx>,
    ) -> Arc<FxHashMap<DefId, Vec<(CrateNum, Symbol)>>> {
        let mut defs: FxHashMap<_, Vec<_>> = FxHashMap::default();

        for cnum in cx
            .crates(())
            .iter()
            .copied()
            .filter(|cnum| cx.extern_crate(*cnum).is_some_and(|e| e.is_direct()))
        {
            // For core/std, the prelude is of format crate::prelude::version, which we don't
            // handle for now.
            let crate_name = cx.crate_name(cnum);
            if crate_name == sym::core || crate_name == sym::std {
                continue;
            }

            // For all direct dependencies, check if `::prelude` is defined.
            let Some(prelude) = cx.module_children(cnum.as_def_id()).iter().find(|c| {
                c.ident.name == sym::prelude && matches!(c.res, Res::Def(DefKind::Mod, _))
            }) else {
                continue;
            };
            let prelude = prelude.res.def_id();

            // Obtain all public items in the prelude.
            for child in cx
                .module_children(prelude)
                .iter()
                .filter(|c| c.vis.is_public())
            {
                if let Some(def_id) = child.res.opt_def_id() {
                    defs.entry(def_id)
                        .or_default()
                        .push((cnum, child.ident.name));
                }
            }
        }

        Arc::new(defs)
    }
);
