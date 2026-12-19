// `#[path]` traversal needs a real directory to start from (`..` through a
// non-existent inline-module directory fails at the OS level), hence this file.
#[path = "../../../../src/ports/timely/mod.rs"]
pub mod timely;
