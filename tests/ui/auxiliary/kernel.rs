//@ no-prefer-dynamic
//@ compile-flags: --emit=link

pub mod error {
    pub struct Error;
}

pub mod std_vendor {
    pub fn likely(v: bool) -> bool {
        v
    }
}

pub mod prelude {
    pub use crate::error::Error;
    pub use crate::std_vendor::likely;
}

#[macro_export]
macro_rules! macro_expansion {
    () => {
        let _: $crate::error::Error = ::kernel::error::Error;
        $crate::std_vendor::likely(true);
        ::kernel::std_vendor::likely(true);
    };
}
