#!/usr/bin/env python3
"""[O6 fork] The end-to-end benchmark, built twice (port-audit.md §13.3).

`bench/` is openraft's `benchmarks/minimal` over the port's type configuration `C`. It becomes the
workspace member `orbench` of two workspaces:
 - OUT/orig_ws: a copy of the pinned openraft, unchanged, with `bench/tc_orig.rs` (the port's
   configuration spelled over openraft's types);
 - OUT/ws: the fork (make_fork.py), with `bench/tc_fork.rs` (the port's `C` itself) and the sources
   monomorphized to `C` by the fork's own rule (`Foo<C>` -> `Foo`).
Both build with the same toolchain (env.sh) and the same release profile (thin LTO, one codegen unit,
as `benchmarks/minimal` sets). Usage: make_bench.py OUT"""
import os, re, shutil, subprocess, sys

G = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(G, "../../../.."))
sys.path.insert(0, G)
OUT = os.path.abspath(sys.argv[1])
B = os.path.join(G, "bench")

CARGO = """[package]
name = "orbench"
version = "0.1.0"
edition = "2024"

[dependencies]
openraft = { path = "../openraft", features = ["type-alias"] }
anyhow   = { workspace = true }
futures  = { workspace = true }
tokio    = { workspace = true, features = ["rt-multi-thread", "macros", "sync", "time"] }
"""

PROFILE = """
[profile.release]
debug = 2
split-debuginfo = "packed"
lto = "thin"
codegen-units = 1
"""

def mono(s):
    """the fork's rule on the bench sources: drop `C` from generic argument lists"""
    import importlib.util
    spec = importlib.util.spec_from_file_location("mf", os.path.join(G, "make_fork_mono.py"))
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    return "\n".join(m.mono_rt(l) for l in s.split("\n"))

def install(ws, tc, fork):
    d = os.path.join(ws, "orbench")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(os.path.join(d, "src/bin"))
    open(os.path.join(d, "Cargo.toml"), "w").write(CARGO)
    for rel in ["src/lib.rs", "src/store.rs", "src/network.rs", "src/bin/bench.rs"]:
        s = open(os.path.join(B, rel)).read()
        if fork:
            s = mono(s)
        open(os.path.join(d, rel), "w").write(s)
    shutil.copy(os.path.join(B, tc), os.path.join(d, "src/tc.rs"))
    ct = os.path.join(ws, "Cargo.toml")
    c = open(ct).read()
    if '"orbench"' not in c:
        c = c.replace('members = [\n', 'members = [\n    "orbench",\n', 1)
    if 'lto = "thin"' not in c:
        c = re.sub(r"\[profile\.release\]\ndebug = 2\nsplit-debuginfo = \"packed\"\n", PROFILE.lstrip(), c, count=1)
    open(ct, "w").write(c)

ow = os.path.join(OUT, "orig_ws")
os.makedirs(ow, exist_ok=True)
subprocess.check_call(["rsync", "-a", "--delete", "--exclude", "target", "--exclude", ".git", "--exclude", "orbench",
                       os.path.join(ROOT, "third_party/openraft") + "/", ow + "/"])
install(ow, "tc_orig.rs", False)
install(os.path.join(OUT, "ws"), "tc_fork.rs", True)
print("bench: orbench in", ow, "and", os.path.join(OUT, "ws"))
