# Not using prelude

This lint will warn on imports that exist in prelude, but a full path is used instead.
This is a style issue commonly made in the Linux kernel.

For example, the following code is non-optimal:
```rust
use kernel::error::Error;
```

because it is already available via prelude.
This should be used instead.

```rust
use kernel::prelude::*;
```

There's another closely relaterd warning, `klint::not_using_prelude_in_path`, which reports on direct reference such as `kernel::error::Error` in code outside `use`.
This pattern occurs much more frequently compared to the import pattern and it is not clear it's always desirable; therefore is allow-by-default.
Macro calls are not currently checked.

Currently, doctests are ignored by checking if the crate name contains `doctest`.
This should probably be explicitly allowed in kernel Makefile instead, when it gains direct support for `klint`.
