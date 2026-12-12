#!/usr/bin/env python3
"""[TiKV perf] The raft-rs port as a cargo crate named `raft`, for B3 (docs/ghost-log/tikv/perf.md §4,
b2-survey.md): TiKV's `[patch.crates-io] raft` points at it.

The crate carries the port unchanged (src/ports/raftrs, at its own path `crate::ports::raftrs`), the spec and the
ghost-log library the port names (src/protocol/Raft, src/protocol/ghost_log_*.rs, src/common/collections/sets.rs:
Verus keeps datatypes in a plain build, and the ghost fields' types come from there), and, at the crate root,
raft-rs's API over raft-proto's types (`fork/raft_facade.rs`: the conversion layer, b2-survey.md §4 (a)). Verus's
`verus!` macro erases the spec and proof code in a plain cargo build; the imports of erased items are guarded
(ghost_imports.py) and `#[verifier::..]` outside `verus!` becomes a `cfg_attr`, as in make_fork.py.

  make_raft.py --repo REPO --out OUT [--standalone]

OUT/raft is written afresh. `--standalone` also writes OUT/Cargo.toml, a workspace that builds the crate alone
against raft-proto at the port's pin (for checking it without TiKV).
"""
import argparse, os, re, shutil, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from make_fork import VSTD, outside_verus_attrs  # noqa: E402
import ghost_imports  # noqa: E402

RAFT_RS_PIN = "ad13f3d90780f53aea2488c6a4b76c0d334bf136"   # third_party/raft-rs.lock, = TiKV v8.5.8's Cargo.lock

CARGO = """[package]
name = "raft"
version = "0.7.0"
edition = "2021"
description = "[TiKV perf fork] the verified raft-rs port (ghost-log-refinement src/ports/raftrs) behind raft-rs's API"
publish = false

[lib]
path = "src/lib.rs"

[features]
default = ["protobuf-codec"]
# raft-rs's features, accepted so that TiKV's dependency line resolves. The port's own `cfg(feature = ..)`s are
# renamed (`port_..`, never set), so the port compiles as it does under Verus, where no feature is on
protobuf-codec = []
prost-codec = []
default-logger = []

[dependencies]
{vstd}
raft-proto = {{ version = "0.7.0", default-features = false, features = ["protobuf-codec"] }}
protobuf = "2"
bytes = "1"
fxhash = "0.2"
slog = "2"
thiserror = "1"
"""

STANDALONE = """[workspace]
members = ["raft"]
resolver = "2"

[patch.crates-io]
raft-proto = {{ git = "https://github.com/tikv/raft-rs", rev = "{pin}" }}
"""

LIB = """// [TiKV perf fork] the raft-rs port as the `raft` crate (scripts/bench/tikv/perf/make_raft.py).
#![allow(dead_code, unused_imports, unused_variables, unused_mut, unused_macros, unexpected_cfgs, non_snake_case)]
#![allow(non_camel_case_types, unused_parens, clippy::all)]

/// The port, unchanged, at its own path.
pub mod ports;
/// The spec and the ghost-log library the port names (ghost; datatypes kept by the plain build).
pub mod protocol;
/// The collections module the Raft proof names.
pub mod common;

/// raft-rs's API over raft-proto's types, at the crate root.
mod facade;
pub use facade::*;
"""

PROTOCOL_MODS = ["ghost_log_core", "ghost_log_certs", "ghost_log_wire", "ghost_log_outputs", "ghost_log_local",
                 "ghost_log_node", "ghost_log_handle", "ghost_log_stepwise", "ghost_log_segs", "ghost_log_compose", "ghost_log_run", "ghost_log_bind",
                 "ghost_log_defer", "ghost_log_tickets", "ghost_log_group", "ghost_log_tickets_bridge"]


# The fork's edits of the port (each recorded in perf.md §4; the verified code otherwise compiles as it is):
# (file under src/ports/raftrs, old text, new text)
PORT_EDITS = [
    # TiKV writes raft's state through `Raft`'s deref (`raft.pre_vote = ..`, `raft.raft_log.committed = ..`); the port
    # removed `DerefMut` (T4-a: Verus does not model writes through it). Back, outside `verus!`.
    ("raft.rs",
     "// [port, T4-a] `impl DerefMut for Raft<T>` removed: Verus models reads through\n",
     "// [TiKV perf fork] raft-rs's `DerefMut`, back for TiKV's writes through the deref (b2-survey.md §5)\n"
     "impl<T: Storage> DerefMut for Raft<T> {\n"
     "    #[inline]\n"
     "    fn deref_mut(&mut self) -> &mut RaftCore<T> {\n"
     "        &mut self.r\n"
     "    }\n"
     "}\n"
     "// [port, T4-a] `impl DerefMut for Raft<T>` removed: Verus models reads through\n"),
    # TiKV creates every new replica with an empty `ConfState` (it learns the configuration from the snapshot it
    # waits for); raft-rs accepts that, the port refuses it (A11-2, `cs_shape_check`). Accepted again, as raft-rs.
    ("raft.rs",
     "        if !crate::ports::raftrs::coupling::cs_shape_check(conf_state) {\n",
     "        if !(conf_state.voters.is_empty() && conf_state.learners.is_empty() && conf_state.voters_outgoing.is_empty()\n"
     "             && conf_state.learners_next.is_empty()) // [TiKV perf fork] an empty ConfState, as raft-rs (b2-survey.md §5)\n"
     "            && !crate::ports::raftrs::coupling::cs_shape_check(conf_state) {\n"),
    # the type `Changer` returns, named for the facade (raft-rs leaves it unnamed; TiKV infers it)
    ("mod.rs",
     "pub use tracker::{Inflights, Progress, ProgressState, ProgressTracker};\n",
     "pub use tracker::{Inflights, Progress, ProgressState, ProgressTracker};\n"
     "pub use tracker::Configuration as TrackerConfiguration; // [TiKV perf fork] for the facade's `Changer`\n"),
]


def copytree(src, dst):
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns("*.json", "*.toml", "*.md", "*.py"))


def build(repo, out):
    """Write the crate to OUT (afresh)."""
    if os.path.exists(out):
        shutil.rmtree(out)
    src = os.path.join(out, "src")
    os.makedirs(src)
    open(os.path.join(out, "Cargo.toml"), "w").write(CARGO.format(vstd=VSTD))
    open(os.path.join(src, "lib.rs"), "w").write(LIB)

    copytree(os.path.join(repo, "src/ports/raftrs"), os.path.join(src, "ports/raftrs"))
    open(os.path.join(src, "ports/mod.rs"), "w").write("pub mod raftrs;\n")
    for f, a_, b_ in PORT_EDITS:
        p = os.path.join(src, "ports/raftrs", f)
        t = open(p).read()
        if t.count(a_) != 1:
            sys.exit("port edit does not apply (%s): %r" % (f, a_[:60]))
        open(p, "w").write(t.replace(a_, b_))
    copytree(os.path.join(repo, "src/protocol/Raft"), os.path.join(src, "protocol/Raft"))
    for m in PROTOCOL_MODS:
        shutil.copy(os.path.join(repo, "src/protocol", m + ".rs"), os.path.join(src, "protocol"))
    open(os.path.join(src, "protocol/mod.rs"), "w").write(
        "#[allow(non_snake_case)]\npub mod Raft;\n" + "".join("pub mod %s;\n" % m for m in PROTOCOL_MODS))
    os.makedirs(os.path.join(src, "common/collections"))
    shutil.copy(os.path.join(repo, "src/common/collections/sets.rs"), os.path.join(src, "common/collections"))
    open(os.path.join(src, "common/mod.rs"), "w").write("pub mod collections;\n")
    open(os.path.join(src, "common/collections/mod.rs"), "w").write("pub mod sets;\n")
    shutil.copy(os.path.join(HERE, "fork/raft_facade.rs"), os.path.join(src, "facade.rs"))

    files = [os.path.join(r, f) for r, _, fs in os.walk(src) for f in fs if f.endswith(".rs")]
    for p in files:
        t = open(p).read()
        n = outside_verus_attrs(t)
        if p.startswith(os.path.join(src, "ports")):
            n = re.sub(r'\bfeature = "', 'feature = "port_', n)
        if n != t:
            open(p, "w").write(n)
    # to a fixpoint: a re-export guarded in one pass makes the imports through it ghost in the next
    total = [0, 0]
    while True:
        leaves, stmts = ghost_imports.guard(out, files, [], roots=[("crate", src)])
        if not leaves:
            break
        total[0] += leaves; total[1] += stmts
    print("raft crate: ghost imports guarded: %d leaves in %d statements; written to %s" % (total[0], total[1], out))


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--repo", required=True); a.add_argument("--out", required=True)
    a.add_argument("--standalone", action="store_true")
    o = a.parse_args()
    os.makedirs(o.out, exist_ok=True)
    build(o.repo, os.path.join(o.out, "raft"))
    if o.standalone:
        open(os.path.join(o.out, "Cargo.toml"), "w").write(STANDALONE.format(pin=RAFT_RS_PIN))


if __name__ == "__main__":
    main()
