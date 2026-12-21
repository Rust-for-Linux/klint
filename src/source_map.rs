// SPDX-License-Identifier: MIT OR Apache-2.0

//! Source mapping.
//!
//! This implements klint source mapping feature which allows sources file and line number to be
//! remapped. It is intended for remapping rustdoc doc tests in kernel.
//!
//! This feature transforms diagnostics and do not touch `line!()` and `file!()` macros, nor would
//! it affect `#[track_caller]`.

use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use rustc_data_structures::fx::FxHashMap;
use rustc_errors::annotate_snippet_emitter_writer::AnnotateSnippetEmitter;
use rustc_errors::emitter::{
    DynEmitter, Emitter, HumanReadableErrorType, OutputTheme, TimingEvent, stderr_destination,
};
use rustc_errors::json::JsonEmitter;
use rustc_errors::timings::TimingRecord;
use rustc_errors::{Applicability, CodeSuggestion, DiagInner, MultiSpan, Suggestions, TerminalUrl};
use rustc_session::Session;
use rustc_session::output::ErrorOutputType;
use rustc_span::source_map::SourceMap;
use rustc_span::{
    BytePos, FileName, RealFileName, RemapPathScopeComponents, SourceFile, Span, StableSourceFileId,
};

struct SourceMapper {
    source_map: Arc<SourceMap>,

    /// Cached `.map` lookup per generated `SourceFile`.
    maps: FxHashMap<StableSourceFileId, Option<Arc<MappedSourceFile>>>,
}

impl SourceMapper {
    fn map_source(&mut self, sf: Arc<SourceFile>) -> Option<Arc<MappedSourceFile>> {
        let FileName::Real(real_name) = &sf.name else {
            return None;
        };

        if let Some(v) = self.maps.get(&sf.stable_id) {
            return v.clone();
        }

        let loaded = self.do_map_source(sf.clone(), real_name);
        self.maps.insert(sf.stable_id, loaded.clone());
        loaded
    }

    fn do_map_source(
        &self,
        sf: Arc<SourceFile>,
        real_name: &RealFileName,
    ) -> Option<Arc<MappedSourceFile>> {
        let mut map_path = real_name.local_path()?.to_owned().into_os_string();
        map_path.push(".map");
        let map_path = PathBuf::from(map_path);

        let file = match std::fs::File::open(&map_path) {
            Ok(file) => file,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return None,
            Err(err) => {
                warn!("failed to open source map {}: {err}", map_path.display());
                return None;
            }
        };

        let map = match sourcemap::SourceMap::from_reader(file) {
            Ok(map) => map,
            Err(err) => {
                warn!("failed to parse source map {}: {err}", map_path.display());
                return None;
            }
        };

        let source_count = map.get_source_count() as usize;
        let source_files = Vec::from_fn(source_count, |_| OnceLock::new());

        Some(Arc::new(MappedSourceFile {
            sf,
            rustc_sm: self.source_map.clone(),
            map,
            map_path,
            source_files,
        }))
    }

    fn map_bytepos(&mut self, pos: BytePos, end: bool) -> Option<BytePos> {
        let lookup_pos = if end {
            BytePos(pos.0.checked_sub(1)?)
        } else {
            pos
        };
        let sf = self.source_map.lookup_source_file(lookup_pos);
        let mapped = self.map_source(sf)?;
        mapped.map_bytepos(pos, end)
    }

    fn map_span(&mut self, span: Span) -> Span {
        if span.is_dummy() {
            return span;
        }

        let data = span.data();
        let Some(mapped_lo) = self.map_bytepos(data.lo, false) else {
            return span;
        };
        let mapped_hi = if data.hi <= data.lo {
            mapped_lo
        } else {
            let Some(mapped_hi) = self.map_bytepos(data.hi, true) else {
                return span;
            };
            mapped_hi
        };

        Span::new(mapped_lo, mapped_hi, data.ctxt, data.parent)
    }
}

struct MappedSourceFile {
    sf: Arc<SourceFile>,
    rustc_sm: Arc<SourceMap>,

    map_path: PathBuf,
    map: sourcemap::SourceMap,
    source_files: Vec<OnceLock<Option<Arc<SourceFile>>>>,
}

impl MappedSourceFile {
    fn get_orig_source_file(&self, src_id: u32) -> Option<Arc<SourceFile>> {
        let idx = src_id as usize;
        let slot = self.source_files.get(idx)?;

        slot.get_or_init(|| {
            let src_path_str = self.map.get_source(src_id)?;

            let resolved_path = self
                .map_path
                .parent()
                .unwrap_or(Path::new(""))
                .join(src_path_str);
            let resolved_path = resolved_path.normalize_lexically().unwrap_or(resolved_path);

            let orig_sf = if let Some(contents) = self.map.get_source_contents(src_id) {
                let real_name = self
                    .rustc_sm
                    .path_mapping()
                    .to_real_filename(self.rustc_sm.working_dir(), &resolved_path);

                self.rustc_sm
                    .new_source_file(FileName::Real(real_name), contents.to_owned())
            } else {
                match self.rustc_sm.load_file(&resolved_path) {
                    Ok(sf) => sf,
                    Err(err) => {
                        warn!(
                            "failed to load source-mapped original file {}: {err}",
                            resolved_path.display()
                        );
                        None?
                    }
                }
            };

            Some(orig_sf)
        })
        .clone()
    }

    fn map_bytepos(&self, bytepos: BytePos, end: bool) -> Option<BytePos> {
        // Because source map maps characters, and `BytePos` is more like cursors between characters,
        // if `end` is true, we use the mapping of the previous character instead and place
        // `BytePos` after it. This is to avoid the case where character at `hi` is mapped differently.
        let lookup_pos = if end {
            BytePos(bytepos.0.checked_sub(1)?)
        } else {
            bytepos
        };

        let line = self.sf.lookup_line(self.sf.relative_position(lookup_pos))?;
        let line_str = self.sf.get_line(line)?;
        let line_bounds = self.sf.line_bounds(line);

        // If it's in the middle of a multi-byte sequence, shift it towards the start of sequence.
        // In case of a multi-byte line ending (\r\n), use the end of line (get_line strips line
        // ending).
        let col_in_utf8 = line_str.floor_char_boundary(std::cmp::min(
            (lookup_pos - line_bounds.start).0 as usize,
            line_str.len(),
        ));
        let col_in_utf16: u32 = line_str[..col_in_utf8]
            .chars()
            .map(|c| c.len_utf16() as u32)
            .sum();

        let token = self.map.lookup_token(line as u32, col_in_utf16)?;
        if token.get_dst_line() != line as u32 || !token.has_source() {
            // No mapping exists for this token.
            return None;
        }

        let orig_sf = self.get_orig_source_file(token.get_src_id())?;
        let orig_line = token.get_src_line() as usize;
        let orig_col_in_utf16 =
            (token.get_src_col() + col_in_utf16.saturating_sub(token.get_dst_col())) as usize;

        if orig_line >= orig_sf.count_lines() {
            warn!(
                "invalid line mapping, {} does not have {orig_line} lines",
                orig_sf.name.display(RemapPathScopeComponents::DIAGNOSTICS)
            );
            return None;
        }

        let orig_line_str = orig_sf.get_line(orig_line)?;
        let orig_line_bounds = orig_sf.line_bounds(orig_line);

        let mut acc = 0;
        let orig_col_in_utf8 = orig_line_str
            .char_indices()
            .skip_while(|(_, ch)| {
                if acc >= orig_col_in_utf16 {
                    return false;
                }
                acc += ch.len_utf16();
                true
            })
            .nth(end as usize)
            .map(|(pos, _)| pos)
            .unwrap_or(orig_line_str.len());

        Some(BytePos(orig_line_bounds.start.0 + orig_col_in_utf8 as u32))
    }
}

struct SourceMapEmitter {
    inner: Box<DynEmitter>,
    source_map: Arc<SourceMap>,
    mapper: SourceMapper,
}

impl SourceMapEmitter {
    fn remap_multispan(&mut self, span: &mut MultiSpan) {
        let mut new = MultiSpan::new();
        for &sp in span.primary_spans() {
            new.push_primary_span(self.mapper.map_span(sp));
        }
        for (sp, label) in span.span_labels_raw() {
            new.push_span_diag(self.mapper.map_span(*sp), label.clone());
        }
        for &sp in span.span_context() {
            new.push_span_context(self.mapper.map_span(sp));
        }
        *span = new;
    }

    fn remap_suggestion(&mut self, sugg: &mut CodeSuggestion) {
        let mut downgrade_applicability = false;
        for subst in &mut sugg.substitutions {
            for part in &mut subst.parts {
                let mapped = self.mapper.map_span(part.span);
                if mapped != part.span {
                    if part.snippet.contains('\n') {
                        // For remapped sources like rustdoc, multi-line suggestion is not going to
                        // be applicable as is.
                        downgrade_applicability = true;
                    } else if part.span.lo() != part.span.hi() {
                        let orig_snippet = self.source_map.span_to_snippet(part.span).ok();
                        let mapped_snippet = self.source_map.span_to_snippet(mapped).ok();
                        if orig_snippet != mapped_snippet {
                            // If source doesn't match up, we also need downgrade applicability,
                            // while still displaying the original snippet to the user.
                            downgrade_applicability = true;
                        }
                    }
                    part.span = mapped;
                }
            }
        }
        if downgrade_applicability && sugg.applicability == Applicability::MachineApplicable {
            sugg.applicability = Applicability::MaybeIncorrect;
        }
    }

    fn remap_diag(&mut self, diag: &mut DiagInner) {
        self.remap_multispan(&mut diag.span);
        for child in &mut diag.children {
            self.remap_multispan(&mut child.span);
        }
        match &mut diag.suggestions {
            Suggestions::Enabled(suggs) => {
                for sugg in suggs {
                    self.remap_suggestion(sugg);
                }
            }
            Suggestions::Sealed(suggs) => {
                for sugg in suggs.iter_mut() {
                    self.remap_suggestion(sugg);
                }
            }
            Suggestions::Disabled => {}
        }
    }
}

impl Emitter for SourceMapEmitter {
    fn emit_diagnostic(&mut self, mut diag: DiagInner) {
        self.remap_diag(&mut diag);
        self.inner.emit_diagnostic(diag);
    }

    fn emit_artifact_notification(&mut self, path: &Path, artifact_type: &str) {
        self.inner.emit_artifact_notification(path, artifact_type);
    }

    fn emit_timing_section(&mut self, record: TimingRecord, event: TimingEvent) {
        self.inner.emit_timing_section(record, event);
    }

    fn emit_future_breakage_report(&mut self, mut diags: Vec<DiagInner>) {
        for diag in &mut diags {
            self.remap_diag(diag);
        }
        self.inner.emit_future_breakage_report(diags);
    }

    fn emit_unused_externs(&mut self, lint_level: rustc_lint::Level, unused_externs: &[&str]) {
        self.inner.emit_unused_externs(lint_level, unused_externs);
    }

    fn should_show_explain(&self) -> bool {
        self.inner.should_show_explain()
    }

    fn supports_color(&self) -> bool {
        self.inner.supports_color()
    }

    fn source_map(&self) -> Option<&SourceMap> {
        self.inner.source_map()
    }
}

// Vendored from rustc_session/session.rs which is private.
#[allow(rustc::bad_opt_access)]
fn default_emitter(
    sopts: &rustc_session::config::Options,
    source_map: Arc<SourceMap>,
) -> Box<DynEmitter> {
    let macro_backtrace = sopts.unstable_opts.macro_backtrace;
    let track_diagnostics = sopts.unstable_opts.track_diagnostics;
    let terminal_url = match sopts.unstable_opts.terminal_urls {
        TerminalUrl::Auto => {
            match (
                std::env::var("COLORTERM").as_deref(),
                std::env::var("TERM").as_deref(),
            ) {
                (Ok("truecolor"), Ok("xterm-256color"))
                    if sopts.unstable_features.is_nightly_build() =>
                {
                    TerminalUrl::Yes
                }
                _ => TerminalUrl::No,
            }
        }
        t => t,
    };

    let source_map = if sopts.unstable_opts.link_only {
        None
    } else {
        Some(source_map)
    };

    match sopts.error_format {
        ErrorOutputType::HumanReadable { kind, color_config } => {
            let HumanReadableErrorType {
                no_graphics,
                short,
                unicode,
            } = kind;
            let emitter = AnnotateSnippetEmitter::new(stderr_destination(color_config))
                .sm(source_map)
                .short_message(short)
                .diagnostic_width(sopts.diagnostic_width)
                .macro_backtrace(macro_backtrace)
                .track_diagnostics(track_diagnostics)
                .terminal_url(terminal_url)
                .theme(if unicode {
                    OutputTheme::Unicode
                } else {
                    OutputTheme::Ascii
                })
                .ignored_directories_in_source_blocks(
                    sopts
                        .unstable_opts
                        .ignore_directory_in_diagnostics_source_blocks
                        .clone(),
                )
                .no_graphics(no_graphics);
            Box::new(emitter.ui_testing(sopts.unstable_opts.ui_testing))
        }
        ErrorOutputType::Json {
            pretty,
            json_rendered,
            color_config,
        } => Box::new(
            JsonEmitter::new(
                Box::new(std::io::BufWriter::new(std::io::stderr())),
                source_map,
                pretty,
                json_rendered,
                color_config,
            )
            .ui_testing(sopts.unstable_opts.ui_testing)
            .ignored_directories_in_source_blocks(
                sopts
                    .unstable_opts
                    .ignore_directory_in_diagnostics_source_blocks
                    .clone(),
            )
            .diagnostic_width(sopts.diagnostic_width)
            .macro_backtrace(macro_backtrace)
            .track_diagnostics(track_diagnostics)
            .terminal_url(terminal_url),
        ),
    }
}

pub(crate) fn install_emitter(sess: &Session) {
    let source_map = sess.psess.clone_source_map();
    // We cannot retrieve the existing emitter so just create an identical one to rustc's.
    let inner = default_emitter(&sess.opts, source_map.clone());
    sess.dcx().set_emitter(Box::new(SourceMapEmitter {
        inner,
        mapper: SourceMapper {
            source_map: source_map.clone(),
            maps: FxHashMap::default(),
        },
        source_map,
    }));
}
