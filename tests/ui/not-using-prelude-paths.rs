//@ aux-build:kernel.rs

#![warn(klint::not_using_prelude_in_path)]

extern crate kernel;

use kernel::error::{self, Error as MyError};
use kernel::prelude::*;
use kernel::std_vendor;

pub fn bad(_: kernel::error::Error) {
    let _ = ::kernel::error::Error;
    std_vendor::likely(true);
}

pub fn good(_: MyError, _: Error) {
    let _ = Error;
    likely(true);
    kernel::macro_expansion!();
}

pub fn shadowed() {
    let _: error::Error = MyError;
    struct Error;
    let _ = Error;
}

pub fn block_globs() {
    {
        // A different type with the same name makes qualification necessary.
        use core::fmt::*;
        let _: error::Error = MyError;
    }
    {
        // An unrelated glob does not hide the warning.
        use core::marker::*;
        let _: error::Error = MyError;
    }
    {
        // Importing the same definition is not a conflict.
        use kernel::error::*;
        let _: error::Error = MyError;
    }
    {
        // An explicit import wins over the competing glob in this block.
        use core::fmt::*;
        use kernel::prelude::Error;
        let _: error::Error = MyError;
    }
}

mod local_module_glob {
    pub(super) use core::fmt::Error;
    fn likely(_: bool) {}
}

pub fn local_module_glob_visibility() {
    use local_module_glob::*;
    let _: error::Error = MyError;
    std_vendor::likely(true);
}

mod external_module_globs {
    use core::fmt::*;
    use kernel::prelude::*;

    pub fn qualified() {
        let _: kernel::error::Error = kernel::prelude::Error;
        kernel::std_vendor::likely(true);
    }
}

pub fn duplicate_globs() {
    use kernel::{error::*, prelude::*};
    let _: Error = kernel::error::Error;
}
