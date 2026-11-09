#!/usr/bin/env python3
"""[QD7-2] The fork (docs/ghost-log/qdrant/perf.md): Qdrant at the pin with the port's consensus state machine in place
of Qdrant's, the ghost code left to Verus's `verus!` macro to erase in a plain cargo build.

  make_fork.py --repo REPO --out TREE

REPO: this repository (third_party/qdrant must be fetched, src/ports/qdrant and src/protocol/Qdrant are read). TREE:
a git worktree of third_party/qdrant at the pin, created if missing and reset to the pin otherwise.

What the fork is, file by file (`lib/storage/src/content_manager/consensus_state_machine/`):
- `mod.rs`, `action.rs`, `state/{mod,apply,plan}.rs`: the port's files, with the imports re-anchored. Qdrant's own
  `tests/` module stays and runs against the port.
- Back from upstream (`port-audit.md`): `NodeContext::from_storage_config` (QT11, the host's), `Action::collection`
  (not ported), and the bodies the port replaced with trusted stand-ins (QT6): `NodeContext::collection_config`,
  `NodeContext::shard_distribution`, `CollectionConfigDiff::apply`.
- `port/`: the port's own modules the plain build still compiles, because Verus erases only spec and proof bodies
  (datatypes and signatures stay): the coupling (`couple.rs`), the replay test (`replay.rs`), the support functions
  (`support_specs.rs`, with the QT6 stand-ins calling the real functions), the model (`protocol/Qdrant`), and two
  re-export modules, `deps.rs` and `ops.rs`, that give Qdrant's real types the names the port imports.
- `lib/storage/Cargo.toml`: vstd (the release that verified the port) as a dependency.
The port's `csm/aliases.rs` is not mounted: the fork calls Qdrant's own `toc::apply_alias_actions`.
"""
import argparse, os, re, shutil, subprocess

VSTD = 'vstd = { git = "https://github.com/verus-lang/verus.git", rev = "7d829946231d6413a398f6e4160cdfe951261dad" }'
CSM = "lib/storage/src/content_manager/consensus_state_machine"
FILES = ["mod.rs", "action.rs", "state/mod.rs", "state/apply.rs", "state/plan.rs"]

DEPS = """//! [QD7 fork] The names the port imports from `deps.rs`, given to Qdrant's real types.
#![allow(unused_imports)]
pub use std::collections::HashMap;
pub use ahash::AHashMap;
pub use collection::collection_state::{ShardInfo, State};
pub use collection::config::{CollectionConfigInternal, CollectionParams, PayloadStorageParams, ShardingMethod, WalConfig};
pub use collection::operations::cluster_ops::ReshardingDirection;
pub use collection::operations::config_diff::{CollectionParamsDiff, DiffConfig, HnswConfigDiff, OptimizersConfigDiff, QuantizationConfigDiff, WalConfigDiff};
pub use collection::operations::types::{PeerMetadata, SparseVectorParams, SparseVectorsConfig, VectorsConfig, VectorsConfigDiff};
pub use collection::optimizers_builder::OptimizersConfig;
pub use collection::shards::CollectionId;
pub use collection::shards::replica_set::replica_set_state::ReplicaState;
pub use collection::shards::resharding::{ReshardKey, ReshardState, ReshardingStage};
pub use collection::shards::shard::{PeerId, ShardId};
pub use collection::shards::transfer::{ShardTransfer, ShardTransferKey, ShardTransferMethod};
pub use crate::content_manager::alias_mapping::AliasMapping;
pub use crate::content_manager::errors::{StorageError, StorageResult};
pub use crate::quota::QuotaConfig;
pub use crate::types::{PeerAddressById, PeerMetadataById};
pub use segment::data_types::collection_defaults::CollectionConfigDefaults;
pub use segment::types::{Filter, HnswConfig, Payload, PayloadFieldSchema, PayloadKeyType, QuantizationConfig, ShardKey, StrictModeConfig, VectorNameBuf};
pub use segment::json_path::JsonPath;
pub use shard::payload_index_schema::PayloadIndexSchema;
pub use shard::operations::vector_name_ops::VectorNameConfig;
pub use semver::Version;
pub use tonic::transport::Uri;
pub use serde_json::Value as JsonValue;
pub use uuid::Uuid;
pub type Alias = String;
"""

OPS = """//! [QD7 fork] The names the port imports from `ops.rs`, given to Qdrant's real operation types.
#![allow(unused_imports)]
pub use crate::content_manager::collection_meta_ops::*;
pub use crate::content_manager::consensus_ops::ConsensusOperations;
pub use crate::content_manager::shard_distribution::ShardDistributionProposal;
pub use crate::content_manager::consensus_ops::SnapshotStatus;
pub use collection::shards::replica_set::Change;
pub use collection::shards::transfer::ShardTransferRestart;
"""

# the port's module paths, re-anchored in the fork (longest first)
PATHS = [
    ("crate::ports::qdrant::csm::aliases::apply_alias_actions", "crate::content_manager::toc::apply_alias_actions"),
    ("crate::ports::qdrant::csm", "crate::content_manager::consensus_state_machine"),
    ("crate::ports::qdrant::deps", "crate::content_manager::consensus_state_machine::port::deps"),
    ("crate::ports::qdrant::ops", "crate::content_manager::consensus_state_machine::port::ops"),
    ("crate::ports::qdrant::support_specs", "crate::content_manager::consensus_state_machine::port::support_specs"),
    ("crate::ports::qdrant::couple", "crate::content_manager::consensus_state_machine::port::couple"),
    ("crate::ports::qdrant::replay", "crate::content_manager::consensus_state_machine::port::replay"),
    ("crate::protocol::Qdrant", "crate::content_manager::consensus_state_machine::port::protocol::Qdrant"),
]

# QT6 stand-ins in support_specs.rs: the body each gets in the fork (the real call the port's comment names)
STANDINS = {
    "json_is_null": "{\n    value.is_null()\n}",
    "add_vector_to_config": "{\n    collection::collection::vector_name_schema::add_vector_to_config(params, vector_name, config)"
                            ".map_err(StorageError::from)\n}",
    "remove_vector_from_config": "{\n    collection::collection::vector_name_schema::remove_vector_from_config(params, vector_name)\n}",
    "defaults_shard_number": "{\n    defaults.get_shard_number(1, 1)\n}",
}


def sh(*a, **k):
    return subprocess.run(a, check=True, **k)


def fn_span(src, header_re, start=0):
    """The span of the first item whose header matches `header_re` (doc comments and attributes above it included),
    up to its closing brace."""
    m = re.compile(header_re, re.M).search(src, start)
    if not m:
        raise SystemExit(f"not found: {header_re}")
    # back up over attributes and doc comments
    b = m.start()
    lines = src[:b].split("\n")
    while len(lines) > 1 and re.match(r"^\s*(#\[|///|//!)", lines[-2]):
        lines.pop(-2)
    b = len("\n".join(lines[:-1])) + 1 if len(lines) > 1 else 0
    i = src.index("{", m.end() - 1 if src[m.end() - 1] == "{" else m.end())
    depth = 0
    for j in range(i, len(src)):
        if src[j] == "{":
            depth += 1
        elif src[j] == "}":
            depth -= 1
            if depth == 0:
                return b, j + 1
    raise SystemExit(f"unbalanced: {header_re}")


def splice(port_src, up_src, header_re):
    pb, pe = fn_span(port_src, header_re)
    ub, ue = fn_span(up_src, header_re)
    return port_src[:pb] + up_src[ub:ue] + port_src[pe:]


def body_of(src, name):
    m = re.search(r"pub fn " + name + r"\b", src)
    i = src.index("{", m.end())
    # the signature may hold braces in `ensures` (none here); find the body's opening brace after the return type
    depth = 0
    for j in range(i, len(src)):
        if src[j] == "{":
            depth += 1
        elif src[j] == "}":
            depth -= 1
            if depth == 0:
                return i, j + 1
    raise SystemExit(name)


def reanchor(s):
    for a, b in PATHS:
        s = s.replace(a, b)
    # QT3 reverted: the fork reaches the mapping through `ShardKeyMapping`'s `Deref`, as upstream does
    s = s.replace(".shards_key_mapping.shard_key_to_shard_ids.", ".shards_key_mapping.")
    s = re.sub(r"^\s*use crate::content_manager::consensus_state_machine::port::log;\n", "", s, flags=re.M)
    s = s.replace("use crate::ports::qdrant::log;\n", "")
    return s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    q = os.path.join(a.repo, "third_party/qdrant")
    pin = open(os.path.join(a.repo, "third_party/qdrant.lock")).read().split("commit=")[1].split()[0]
    if not os.path.isdir(a.out):
        sh("git", "-C", q, "worktree", "add", "-q", "--detach", a.out, pin)
    else:
        sh("git", "-C", a.out, "checkout", "-q", "--detach", pin)
        sh("git", "-C", a.out, "checkout", "-q", "--", ".")
        sh("git", "-C", a.out, "clean", "-qfd", CSM)
    up = {f: open(os.path.join(a.out, CSM, f)).read() for f in FILES}
    port = os.path.join(a.repo, "src/ports/qdrant")
    out = os.path.join(a.out, CSM)

    # the port's CSM files
    for f in FILES:
        s = reanchor(open(os.path.join(port, "csm", f)).read())
        if f == "mod.rs":
            s = s.replace("pub mod action;\npub mod aliases;\npub mod state;\n",
                          "pub mod action;\npub mod state;\npub(crate) mod port; // [QD7 fork]\n#[cfg(test)]\npub(crate) mod tests;\n")
            # back from upstream: the host's constructor, and the trusted bodies the port replaced
            for h in [r"^    pub fn shard_distribution\(", r"^    pub fn collection_config\("]:
                s = splice(s, up[f], h)
            b, e = fn_span(up[f], r"^    pub fn from_storage_config\(")
            s = s.replace("impl NodeContext {\n", "impl NodeContext {\n" + up[f][b:e] + "\n\n", 1)
            s = s.replace("use std::num::NonZeroU32;\n", "use std::num::NonZeroU32;\n\nuse collection::config;\nuse crate::types::StorageConfig;\n", 1)
        if f == "action.rs":
            s = splice(s, up[f], r"^    pub fn apply\(&self, config: &mut CollectionConfigInternal\)")
            b, e = fn_span(up[f], r"^impl Action \{")
            s = s.rstrip() + "\n\n// [QD7 fork] not ported (`Action::collection`), upstream's\n" + up[f][b:e] + "\n"
        os.makedirs(os.path.dirname(os.path.join(out, f)), exist_ok=True)
        open(os.path.join(out, f), "w").write(s)

    # the port's own modules
    pd = os.path.join(out, "port")
    os.makedirs(os.path.join(pd, "protocol"), exist_ok=True)
    open(os.path.join(pd, "mod.rs"), "w").write(
        "//! [QD7 fork] The port's own modules the plain build compiles (Verus erases spec and proof bodies only).\n"
        "#![allow(unused_imports, unused_variables, dead_code, non_snake_case)]\n"
        "pub mod deps;\npub mod ops;\npub mod support_specs;\npub mod couple;\npub mod replay;\npub mod protocol;\n")
    open(os.path.join(pd, "deps.rs"), "w").write(DEPS)
    open(os.path.join(pd, "ops.rs"), "w").write(OPS)
    for f in ["couple.rs", "replay.rs", "support_specs.rs"]:
        s = reanchor(open(os.path.join(port, f)).read())
        if f == "support_specs.rs":
            for name, body in STANDINS.items():
                b, e = body_of(s, name)
                s = s[:b] + body + s[e:]
            # the whole-function stand-ins are replaced at their callers (mod.rs, action.rs): drop them here
            for name in ["config_diff_apply", "node_collection_config"]:
                b, e = fn_span(s, r"^pub fn " + name + r"\b")
                s = s[:b] + s[e:]
            # the type specifications of the opaque shims are Verus's only (the fork has the real types)
            s = re.sub(r"#\[verifier::external_type_specification\]\n(#\[verifier::[^\n]*\]\n)*pub struct Ex\w+(<[^>]*>)?\([^;]*\);\n", "", s)
            # `ShardKeyMapping` cannot be named outside collection: the two wrappers take what derefs to its map
            M = "HashMap<ShardKey, HashSet<ShardId>>"
            s = s.replace("pub fn extend_key_mapping(mapping: &mut ShardKeyMapping,",
                          f"pub fn extend_key_mapping<M: std::ops::DerefMut<Target = {M}>>(mapping: &mut M,")
            s = s.replace("    mapping\n        .shard_key_to_shard_ids\n        .entry(", "    mapping\n        .entry(")
            s = s.replace("pub fn shard_key_of(mapping: &ShardKeyMapping,",
                          f"pub fn shard_key_of<M: std::ops::Deref<Target = {M}>>(mapping: &M,")
        open(os.path.join(pd, f), "w").write(s)
    shutil.copytree(os.path.join(a.repo, "src/protocol/Qdrant"), os.path.join(pd, "protocol/Qdrant"))
    for r, _, fs in os.walk(os.path.join(pd, "protocol/Qdrant")):
        for f in fs:
            p = os.path.join(r, f)
            t = reanchor(open(p).read())
            open(p, "w").write(t)
    open(os.path.join(pd, "protocol/mod.rs"), "w").write("#[allow(non_snake_case)]\npub mod Qdrant;\n")

    # ghost imports and Verus attributes outside `verus!`
    sh("python3", os.path.join(os.path.dirname(os.path.abspath(__file__)), "fork_ghost_imports.py"), out)

    # vstd
    c = os.path.join(a.out, "lib/storage/Cargo.toml")
    s = open(c).read()
    if "vstd" not in s:
        s = s.replace("[dependencies]\n", "[dependencies]\n" + VSTD + "\n", 1)
        open(c, "w").write(s)
    print("fork:", a.out)


if __name__ == "__main__":
    main()
