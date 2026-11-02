"""[D5 fork] Layout: timely's `progress` and `order` become re-exports of the port; the port and its
spec are modules of the timely crate; vstd is a dependency. Usage: fork_layout.py TIMELY_CRATE_DIR"""
import sys, os
T = sys.argv[1]
subs = ["frontier","reachability","operate","broadcast","subgraph","timestamp","change_batch","stamp"]
for f in os.listdir(T + "/src/progress"): os.remove(T + "/src/progress/" + f)
body = "//! [D5 fork] timely's `progress` module is the verified port (src/ports/timely/progress).\n#![allow(missing_docs)]\npub use crate::ports::timely::progress::*;\n"
for m in subs: body += f"pub mod {m} {{ pub use crate::ports::timely::progress::{m}::*; }}\n"
open(T + "/src/progress/mod.rs", "w").write(body)
open(T + "/src/order.rs", "w").write("//! [D5 fork] timely's `order` module is the verified port (src/ports/timely/order.rs).\n#![allow(missing_docs)]\npub use crate::ports::timely::order::*;\n")
s = open(T + "/src/lib.rs").read()
s = s.replace("#![forbid(missing_docs)]", "#![allow(missing_docs)]\n// [D5 fork] what the port's modules need at the crate root\n#![allow(unused_imports, unused_attributes, non_snake_case, dead_code, unused_variables, unused_mut, unexpected_cfgs)]")
s = s.replace("pub mod worker;\n", "pub mod worker;\n/// [D5 fork] the verified port and the spec it refines\npub mod ports;\n#[allow(non_snake_case)]\npub mod protocol;\nmod fork_impls;\n", 1)
open(T + "/src/lib.rs", "w").write(s)
c = open(T + "/Cargo.toml").read()
c = c.replace("[dependencies]\n", "[dependencies]\nvstd = { git = \"https://github.com/verus-lang/verus.git\", rev = \"3cf18325f0fd0c3040fbdec8c0f2255c0504c91a\" }\n", 1)
open(T + "/Cargo.toml", "w").write(c)
open(T + "/src/ports/mod.rs", "w").write("pub mod timely;\n")
lib = sorted(f[:-3] for f in os.listdir(T + "/src/protocol") if f.startswith("ghost_log_") and f.endswith(".rs"))
open(T + "/src/protocol/mod.rs", "w").write("#[allow(non_snake_case)] pub mod Timely;\n"
    + "".join(f"pub mod {m};\n" for m in lib))   # [perf 2026-11-02] the common ghost-log library (since R2)
m = open(T + "/src/ports/timely/mod.rs").read()
m = m.replace("pub mod dataflow;\n", "// [D5 fork] the D6 dataflow copy is not part of the first fork\n// pub mod dataflow;\n")
open(T + "/src/ports/timely/mod.rs", "w").write(m)
# timely's own impls of the port's traits: the default `less_than` the port copies into impls (T3)
p = T + "/src/dataflow/operators/capability.rs"; s = open(p).read()
a = "impl<T: Timestamp> PartialOrder for Capability<T> {\n"
assert s.count(a) == 1
s = s.replace(a, a + "    // [D5 fork] the port's `PartialOrder` has no default `less_than` (T3)\n    fn less_than(&self, other: &Self) -> bool { self.less_equal(other) && self != other }\n")
open(p, "w").write(s)
print("ok layout")
