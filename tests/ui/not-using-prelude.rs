//@ aux-build:kernel.rs

extern crate kernel;

use kernel::error::Error;
use kernel::std_vendor::likely;

// Rename is okay.
use kernel::std_vendor::likely as unlikely;

fn main() {
    let _ = Error;
    likely(true);
    unlikely(true);
}
