#!/usr/bin/env python3
"""Prepare an isolated crate; no source algorithm is rewritten or mocked.

Current iterator modules are included from byte-for-byte copies of the clean pinned
checkout. Historical closest.rs and its child are exported byte-for-byte from the
parent and fix of #4932, retaining their licenses. Only harness glue is generated.
The historical witness uses current real key/dependency types, not a reconstruction
of the full 2023 dependency graph. It is an iterator progress regression, not a
safety counterexample or a verification of the complete DHT.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

LOCK = dict(line.split("=", 1) for line in
            (Path(__file__).resolve().parents[3] / "third_party/libp2p-kad.lock").read_text().splitlines())
PIN = LOCK["commit"]
FIX = "d8d548250092752958a96ae7fd83b8ab553839be"
SOURCE = LOCK["source"]


def main():
    upstream, out = (Path(arg).resolve() for arg in sys.argv[1:])
    here = Path(__file__).resolve().parent

    def git(*args):
        return subprocess.check_output(["git", "-C", str(upstream), *args])

    if git("rev-parse", "HEAD").decode().strip() != PIN:
        raise SystemExit(f"Expected upstream HEAD {PIN}")
    subprocess.run(["git", "-C", str(upstream), "diff", "--exit-code", PIN, "--"],
                   check=True, stdout=subprocess.DEVNULL)
    original = git("show", f"{PIN}:{SOURCE}")
    if hashlib.sha256(original).hexdigest() != LOCK["sha256"]:
        raise SystemExit("Pinned closest.rs hash differs from third_party/libp2p-kad.lock")
    if (upstream / SOURCE).read_bytes() != original:
        raise SystemExit("Pinned closest.rs differs from its git blob")
    parent = git("rev-parse", f"{FIX}^").decode().strip()
    if "#4932" not in git("show", "-s", "--format=%B", FIX).decode():
        raise SystemExit("Historical fix does not identify #4932")
    before = git("show", f"{parent}:{SOURCE}").decode()
    after = git("show", f"{FIX}:{SOURCE}").decode()
    # Refuse to label an invented mutation as the historical overwrite.
    assert "progress = self.closest_peers.keys().next() == Some(&distance)" in before
    assert "progress = self.closest_peers.keys().next() == Some(&distance) || progress;" in after

    out.mkdir(parents=True, exist_ok=True)
    def copy_module(source, destination):
        destination = out / destination
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes((upstream / "protocols/kad/src" / source).read_bytes())

    copy_module("query/peers/closest.rs", "current/mod.rs")
    copy_module("query/peers/closest/disjoint.rs", "current/disjoint.rs")
    copy_module("record.rs", "record/mod.rs")
    copy_module("record/store.rs", "record/store.rs")
    copy_module("record/store/memory.rs", "record/store/memory.rs")
    # The common parent enum is copied verbatim, excluding only sibling module
    # declarations. In particular, the unused fixed iterator needs Rust 2024;
    # the historical source needs Rust 2021 because its tests use the name gen.
    peers = (upstream / "protocols/kad/src/query/peers.rs").read_text()
    header = peers[:peers.index("//!")]
    declarations = peers[peers.index("use std::borrow::Cow;"):]
    (out / "peer_types.rs").write_text(header + declarations)
    for label, revision in (("historical_before", parent), ("historical_fixed", FIX)):
        base = out / label
        base.mkdir(parents=True, exist_ok=True)
        for suffix, destination in (("closest.rs", "mod.rs"), ("closest/disjoint.rs", "disjoint.rs")):
            path = "protocols/kad/src/query/peers/" + suffix
            (base / destination).write_bytes(git("show", f"{revision}:{path}"))

    def quoted(path):
        return json.dumps(str(path))

    lib = (upstream / "protocols/kad/src/lib.rs").read_text()
    constants = []
    for name in ("K_VALUE", "ALPHA_VALUE"):
        match = re.search(rf"pub const {name}: NonZeroUsize = .*;", lib)
        if match is None:
            raise SystemExit(f"Cannot locate upstream {name} declaration")
        constants.append(match.group())
    # The current closest include shares a private module with snapshot.rs, so
    # the adapter observes/installs states without adding a branch to upstream.
    # Rust 2021 accepts the exact current iterator and original 2023 sources.
    root = f'''#![allow(dead_code)]
use std::borrow::Cow;
use std::num::NonZeroUsize;
use libp2p_identity::PeerId;
{chr(10).join(constants)}
#[path = {quoted(upstream / "protocols/kad/src/kbucket/key.rs")}]
mod kbucket;
#[path = {quoted(out / "record/mod.rs")}]
mod record;
#[path = {quoted(out / "peer_types.rs")}]
mod source_peers;
use source_peers::PeersIterState;
mod current {{
    include!({quoted(out / "current/mod.rs")});
    include!({quoted(here / "snapshot.rs")});
}}
#[path = {quoted(out / "historical_before/mod.rs")}]
mod historical_before;
#[path = {quoted(out / "historical_fixed/mod.rs")}]
mod historical_fixed;
const SOURCE_PIN: &str = "{PIN}";
const SOURCE_SHA256: &str = "{hashlib.sha256(original).hexdigest()}";
const HISTORY_PARENT: &str = "{parent}";
const HISTORY_FIX: &str = "{FIX}";
include!({quoted(here / "upstream.rs")});
'''
    (out / "main.rs").write_text(root)
    (out / "Cargo.toml").write_text(f'''[package]
name = "kad-upstream-witness"
version = "0.0.0"
edition = "2021"
publish = false

[workspace]

[[bin]]
name = "kad-upstream-witness"
path = "main.rs"

[features]
serde = []

[dependencies]
libp2p-core = {{ path = {quoted(upstream / "core")} }}
libp2p-identity = {{ path = {quoted(upstream / "identity")}, features = ["peerid"] }}
bytes = "1.12"
sha2 = "0.11"
uint = "0.10.2"
web-time = "1.1"
instant = "0.1.13"
smallvec = "1.15"
thiserror = "2"

[patch.crates-io]
libp2p-identity = {{ path = {quoted(upstream / "identity")} }}
''')


if __name__ == "__main__":
    main()
