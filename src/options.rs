use std::env;

use getopts::{self, Matches};
use rustc_session::EarlyDiagCtxt;

/// Parsed options.
pub(crate) struct Options {
    pub stack_frame_size_limit: Option<u64>,
    pub source_map: bool,
}

/// Process command line options from `KLINTFLAGS`. Emits messages as appropriate.
pub(crate) fn parse(early_dcx: &EarlyDiagCtxt) -> Options {
    let args = match env::var_os("KLINTFLAGS") {
        Some(args) => {
            let arg = args
                .to_str()
                .unwrap_or_else(|| early_dcx.early_fatal("klint argument is not valid UTF-8"));
            shlex::split(arg).unwrap_or_else(|| {
                early_dcx.early_fatal("cannot split klint arguments (expected shell-style escapes)")
            })
        }
        None => Vec::new(),
    };
    let args = rustc_driver::args::arg_expand_all(early_dcx, &args);

    let matches = handle_options(early_dcx, &args);
    if let Some(arg) = matches.free.first() {
        early_dcx.early_fatal(format!("unexpected klint argument `{arg}`"));
    }

    let stack_frame_size_limit = matches
        .opt_get("stack-frame-size-limit")
        .unwrap_or_else(|_| {
            early_dcx.early_fatal("`--stack-frame-size-limit` must be an positive integer");
        });
    let source_map = matches.opt_present("source-map");
    Options {
        stack_frame_size_limit,
        source_map,
    }
}

enum OptKind {
    Opt,
    Flag,
}

struct OptGroup {
    short_name: &'static str,
    long_name: &'static str,
    desc: &'static str,
    hint: &'static str,
    kind: OptKind,
}

impl OptGroup {
    #[allow(dead_code)]
    const fn new(
        short_name: &'static str,
        long_name: &'static str,
        desc: &'static str,
        hint: &'static str,
    ) -> Self {
        Self {
            short_name,
            long_name,
            desc,
            hint,
            kind: OptKind::Opt,
        }
    }

    const fn flag(short_name: &'static str, long_name: &'static str, desc: &'static str) -> Self {
        Self {
            short_name,
            long_name,
            desc,
            hint: "",
            kind: OptKind::Flag,
        }
    }

    fn name(&self) -> &'static str {
        if self.long_name.is_empty() {
            self.short_name
        } else {
            self.long_name
        }
    }

    fn apply(&self, options: &mut getopts::Options) {
        match self.kind {
            OptKind::Opt => options.optopt(self.short_name, self.long_name, self.desc, self.hint),
            OptKind::Flag => options.optflag(self.short_name, self.long_name, self.desc),
        };
    }
}

const KLINT_OPTGROUPS: &[OptGroup] = &[
    OptGroup::new(
        "",
        "stack-frame-size-limit",
        "Maximum frame size allowed before warning is triggered",
        "LIMIT",
    ),
    OptGroup::flag("", "source-map", "Enable source mapping"),
];

fn handle_options(early_dcx: &EarlyDiagCtxt, args: &[String]) -> Matches {
    let mut options = getopts::Options::new();
    for option in KLINT_OPTGROUPS {
        option.apply(&mut options);
    }

    options.parse(args).unwrap_or_else(|e| {
        match e {
            getopts::Fail::ArgumentMissing(name) => {
                let mut err = early_dcx
                    .early_struct_fatal(format!("argument to klint option '{name}' missing"));
                if let Some(option) = KLINT_OPTGROUPS.iter().find(|option| option.name() == name) {
                    // Print the help just for the option in question.
                    let mut options = getopts::Options::new();
                    option.apply(&mut options);
                    err.help(
                        options
                            .usage_with_format(|it| it.next().unwrap())
                            .trim()
                            .to_string(),
                    );
                }
                err.emit_fatal()
            }
            getopts::Fail::UnrecognizedOption(name) => {
                early_dcx.early_fatal(format!("unrecognized option: '{name}'"))
            }
            getopts::Fail::OptionMissing(_) => bug!("klint have no required options"),
            getopts::Fail::OptionDuplicated(name) => {
                early_dcx.early_fatal(format!("klint option '{name}' given more than once"))
            }
            getopts::Fail::UnexpectedArgument(name) => {
                early_dcx.early_fatal(format!("klint option '{name}' does not take an argument"))
            }
        };
    })
}
