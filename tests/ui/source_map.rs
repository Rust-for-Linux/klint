//@rustc-env:KLINTFLAGS=--source-map
fn mapped_doc_test() {
    let () = 1;
}

fn mapped_unicode() {
    // source map uses UTF-16 so test a emoji case.
    let _ = "🦀"; let () = 1;
}

fn unmapped() {
    let () = 1;
}
