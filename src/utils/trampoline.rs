//! Create trampoline function pointers from a closure.

#[macro_export]
macro_rules! trampoline {
    (
        @args $hrtb:tt
        [$($arg_name:ident: $arg_ty:ty,)*] [] $ignore:tt
        $ret:tt $closure:tt
    ) => {
        $crate::trampoline!(@ret $hrtb [$($arg_name: $arg_ty,)*] $ret $closure)
    };
    (
        @args $hrtb:tt
        [$($arg_name:ident: $arg_ty:ty,)*]
        [$next_arg_ty:ty, $($arg_rest:ty,)*] [$next_arg_name:ident $($name_rest:ident)*]
        $ret:tt $closure:tt
    ) => {
        $crate::trampoline!(
            @args $hrtb
            [$($arg_name: $arg_ty,)* $next_arg_name: $next_arg_ty,]
            [$($arg_rest,)*] [$($name_rest)*]
            $ret $closure
        )
    };

    (@ret $hrtb:tt $args:tt [-> $ret:ty] $closure:tt) => {
        $crate::trampoline!(@gen $hrtb $args [$ret] $closure)
    };
    (@ret $hrtb:tt $args:tt [] $closure:tt) => {
        $crate::trampoline!(@gen $hrtb $args [()] $closure)
    };

    (@gen [$($hrtb:tt)*] [$($arg_name:ident : $arg_ty:ty,)*] [$ret:ty] [$closure:expr]) => {{
        type BoxedFn = Box<dyn $($hrtb)* Fn($($arg_ty),*) -> $ret + Send + Sync + 'static>;
        static STORAGE: ::std::sync::OnceLock<BoxedFn> = ::std::sync::OnceLock::new();

        STORAGE
            .set(::std::boxed::Box::new($closure))
            .unwrap_or_else(|_| panic!("trampoline! called more than once"));

        (|$($arg_name,)*| {
            let func = STORAGE.get().unwrap();
            func($($arg_name),*)
        }) as $($hrtb)* fn($($arg_ty),*) -> $ret
    }};

    ($(for<$($lt:lifetime),* $(,)?>)? fn($($arg_ty:ty),* $(,)?) $(-> $ret:ty)? => $closure:expr) => {
        $crate::trampoline!(
            @args
            [$(for<$($lt),*>)?]
            [] [$($arg_ty,)*] [_a _b _c _d _e _f _g _h]
            [$(-> $ret)?]
            [$closure]
        )
    };
}
