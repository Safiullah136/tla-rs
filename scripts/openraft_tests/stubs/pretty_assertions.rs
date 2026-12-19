// [O6] Stand-in for the `pretty_assertions` dev-dependency: the std assertions (same pass/fail).
use vstd::prelude::*;
pub use std::assert_eq;
pub use std::assert_ne;
