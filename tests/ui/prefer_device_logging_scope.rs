//@aux-build: kernel.rs
//@compile-flags: --extern kernel
#![deny(klint::prefer_device_logging)]
#![deny(unfulfilled_lint_expectations)]
#![allow(
    unused_variables,
    dead_code,
    non_upper_case_globals,
    non_camel_case_types,
    unused_imports
)]

use kernel::{device::Device, pr_info};

mod values {
    pub fn replacement() {}
    pub fn dev() {}
    pub enum Variants {
        dev,
    }
}

fn function_before(dev: &Device) {
    fn dev() {}
    let _: fn() = dev;
    pr_info!("function shadows parameter");
}

fn function_after(dev: &Device) {
    pr_info!("items are visible before their declaration");
    fn dev() {}
}

fn constant(dev: &Device) {
    const dev: u32 = 1;
    pr_info!("constant shadows parameter");
}

fn static_item(dev: &Device) {
    static dev: u32 = 1;
    pr_info!("static shadows parameter");
}

fn constructor(dev: &Device) {
    struct dev;
    pr_info!("constructor shadows parameter");
}

fn tuple_constructor(dev: &Device) {
    struct dev(u32);
    pr_info!("tuple constructor shadows parameter");
}

fn foreign_function(dev: &Device) {
    unsafe extern "C" {
        fn dev();
    }
    pr_info!("foreign function shadows parameter");
}

fn renamed_import(dev: &Device) {
    let _: fn() = dev;
    pr_info!("renamed import shadows parameter");
    use values::replacement as dev;
}

fn nested_import(dev: &Device) {
    use values::{replacement as dev, Variants};
    pr_info!("nested import shadows parameter");
}

fn glob_import(dev: &Device) {
    use values::*;
    let _: fn() = dev;
    pr_info!("glob import shadows parameter");
}

fn variant_glob(dev: &Device) {
    use values::Variants::*;
    let _: values::Variants = dev;
    pr_info!("variant shadows parameter");
}

fn external_glob(write: &Device) {
    use core::fmt::*;
    pr_info!("external module import shadows parameter");
}

fn nested_block(dev: &Device) {
    {
        fn dev() {}
        pr_info!("inner item shadows outer parameter");
    }
}

fn inline_const(dev: &Device) {
    let log = const { || pr_info!("cannot capture through const") };
}

#[expect(klint::prefer_device_logging)]
fn local_over_item(backing: &Device) {
    fn dev() {}
    let dev = backing;
    let backing = ();
    pr_info!("local reference shadows the function");
}

#[expect(klint::prefer_device_logging)]
fn local_over_import(backing: &Device) {
    use values::replacement as dev;
    let dev = backing;
    let backing = ();
    pr_info!("local reference shadows the import");
}

#[expect(klint::prefer_device_logging)]
fn type_item(dev: &Device) {
    struct dev {
        field: u32,
    }
    pr_info!("type namespace does not hide the reference");
}

#[expect(klint::prefer_device_logging)]
fn type_import(dev: &Device) {
    use values::Variants as dev;
    pr_info!("type import does not hide the reference");
}

#[expect(klint::prefer_device_logging)]
fn sibling_block(dev: &Device) {
    {
        fn dev() {}
    }
    pr_info!("sibling block item does not hide the reference");
}

#[expect(klint::prefer_device_logging)]
fn inline_const_parameter(dev: &Device) {
    let log = const { |dev: &Device| pr_info!("parameter inside const is available") };
}

fn main() {}
