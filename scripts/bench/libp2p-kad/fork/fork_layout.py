"""[K5 fork] Layout: the kad crate's sources become the verified port (src/ports/kad, the crate root its `mod.rs`)
with the spec it refines (src/protocol/Kademlia) as a module; paths into the port are re-rooted at the crate;
vstd is a dependency. Usage: fork_layout.py KAD_CRATE_DIR PORT_DIR SPEC_DIR"""
import sys, os, re, shutil
K, PORT, SPEC = sys.argv[1:4]
shutil.rmtree(K + "/src")
shutil.copytree(PORT, K + "/src")
os.rename(K + "/src/mod.rs", K + "/src/lib.rs")
# the spec as `kspec` (the kad crate has a `protocol` module of its own)
os.makedirs(K + "/src/kspec", exist_ok=True)
shutil.copytree(SPEC, K + "/src/kspec/Kademlia")
# [perf] with the ghost-log library the spec and the port name (`protocol::ghost_log_*`, self-contained), also under `kspec`
LIB = sorted(f[:-3] for f in os.listdir(os.path.dirname(SPEC)) if f.startswith("ghost_log_") and f.endswith(".rs"))
for m in LIB:
    shutil.copy(os.path.join(os.path.dirname(SPEC), m + ".rs"), K + "/src/kspec/" + m + ".rs")
open(K + "/src/kspec/mod.rs", "w").write("#[allow(non_snake_case)] pub mod Kademlia;\n" + "".join("pub mod %s;\n" % m for m in LIB))
# the one spec item borrowed from the raft-rs port (a key-model axiom, ghost)
os.makedirs(K + "/src/ports/raftrs", exist_ok=True)
open(K + "/src/ports/mod.rs", "w").write("pub mod raftrs;\n")
open(K + "/src/ports/raftrs/mod.rs", "w").write("pub mod shims;\n")
open(K + "/src/ports/raftrs/shims.rs", "w").write('''//! [K5 fork] the raft-rs port's key-model axiom the kad port's hash maps use (ghost)
use vstd::prelude::*;
verus! {
pub uninterp spec fn key_of<Key, Q: ?Sized>(k: &Q) -> Key;
pub broadcast proof fn axiom_key_of<Q>(k: &Q)
    ensures #[trigger] key_of::<Q, Q>(k) == *k,
{ admit(); }
} // verus!
''')
n = 0
for root, _, fs in os.walk(K + "/src"):
    for f in fs:
        if not f.endswith(".rs"): continue
        p = os.path.join(root, f); s = open(p).read(); t = s.replace("crate::ports::kad::", "crate::").replace("crate::protocol::Kademlia", "crate::kspec::Kademlia").replace("crate::protocol::ghost_log_", "crate::kspec::ghost_log_")
        if t != s: open(p, "w").write(t); n += 1
lib = K + "/src/lib.rs"; s = open(lib).read()
s = s.replace("pub(crate) mod shims;", "pub(crate) mod shims;\n// [K5 fork] the spec the port refines, and the raft-rs port's axiom it borrows\n#[allow(non_snake_case)] pub mod kspec;\npub mod ports;", 1)
s = "#![allow(unused_imports, unused_attributes, non_snake_case, dead_code, unused_variables, unused_mut, unexpected_cfgs, unused_parens, unused_braces)]\n" + s
open(lib, "w").write(s)
c = open(K + "/Cargo.toml").read()
c = c.replace("[dependencies]\n", "[dependencies]\nvstd = { git = \"https://github.com/verus-lang/verus.git\", rev = \"3cf18325f0fd0c3040fbdec8c0f2255c0504c91a\" }\n", 1)
open(K + "/Cargo.toml", "w").write(c)
a = K + "/src/addresses.rs"; t = open(a).read()
t = t.replace("use vstd::prelude::*;", "use vstd::prelude::*;\nuse crate::shims::smallvec::SmallVecSetK3; // [K5 fork] the shim's `set`", 1)
open(a, "w").write(t)
print("ok layout; files re-rooted:", n)
