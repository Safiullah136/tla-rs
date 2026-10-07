#!/usr/bin/env python3
"""[O6] openraft's own unit tests, generated next to the port so they run against it.

The port's files keep openraft's `#[cfg(test)]` module declarations (engine/tests/*, the handlers'
`*_test` modules, raft_state/tests/*, ...). This script writes those files from the pinned original with
the seed's own per-line rules (re-anchoring, monomorphization: `scripts/port_seed_openraft.py`) and the
test-side rewrites below (the handler call form after TO3, the test type configuration = the port's `C`).
Nothing here is verified; the files exist only for `scripts/openraft_tests/run.sh`, which compiles the
port with `--test` through the driver crate in `scripts/openraft_tests/` and runs every test.

Usage: python3 scripts/port_openraft_tests.py [--list]
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import port_seed_openraft as seedmod
import port_openraft_to3 as to3

ROOT = seedmod.ROOT
PORT = seedmod.PORT
TARGETS = os.path.join(ROOT, "scripts/openraft_tests/targets.txt")
LABEL = "O6 test (generated; not verified)"

def origin_of(dest):
    rel = os.path.relpath(dest, PORT)
    if rel.startswith("quorum_set/"):
        return "quorum-set", rel[len("quorum_set/"):]
    return "openraft", rel

TESTING = '''#![verifier::external]
// [O6] Test support: openraft's `engine/testing.rs` for the port's one type configuration (the port is
// monomorphized to `C`, which is openraft's `UTConfig` with `EmptyNode` for the node type).
use crate::ports::openraft::type_config_impl::C;
use crate::ports::openraft::type_config::alias::LeaderIdOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::vote::RaftLeaderIdExt;

/// The unit tests' type configuration.
pub(crate) type UTConfig = C;

/// Type alias for the LeaderId used in unit tests.
pub(crate) type UTLeaderId = crate::ports::openraft::vote::leader_id::leader_id_adv::LeaderId<u64, u64>;

/// Type alias for the CommittedLeaderId used in unit tests (`Committed = Self` for `leader_id_adv`).
pub(crate) type UtClid = UTLeaderId;

/// Builds a log id, for testing purposes.
pub(crate) fn log_id(term: u64, node_id: u64, index: u64) -> LogIdOf {
    LogIdOf::new(<LeaderIdOf as RaftLeaderIdExt>::new_committed(term, node_id), index)
}

/// Any collection as the `Vec` the port's T4 signatures take (generic, so a closure parameter's type is
/// inferred at the call).
pub(crate) fn to_vec<T, I: IntoIterator<Item = T>>(i: I) -> Vec<T> {
    i.into_iter().collect()
}

/// The ids of one leader as the port's `LeaderLogIds` range (openraft passes them as a list; T4).
pub(crate) fn leader_log_ids_of(ids: Vec<LogIdOf>) -> crate::ports::openraft::engine::leader_log_ids::LeaderLogIds<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf> {
    let first = ids.first().expect("non-empty");
    let last = ids.last().expect("non-empty");
    crate::ports::openraft::engine::leader_log_ids::LeaderLogIds::new(first.leader_id, first.index, last.index)
}

/// Create a blank log entry for test (openraft's `testing::blank_ent`).
pub(crate) fn blank_ent(term: u64, node_id: u64, index: u64) -> crate::ports::openraft::type_config::alias::EntryOf {
    <crate::ports::openraft::type_config::alias::EntryOf as crate::ports::openraft::entry::RaftEntry>::new_blank(log_id(term, node_id, index))
}
'''

# Before the seed's rules: the test type configuration is the port's `C` (so monomorphization strips it).
PRE = []   # the test-code rules live in the seed (TEST_RULES), so inline test modules get them too

# After the seed's rules: the handler call form after TO3/TO4. A getter call `eng.vote_handler().m(x)`
# becomes `VoteHandler::m(&mut eng.config, .., x)`; a bound handler `let mut lh = eng.log_handler();`
# becomes the struct literal over the Engine's fields, and `lh.m(x)` the associated call over its fields.
GETTERS = {"vote_handler": "VoteHandler", "log_handler": "LogHandler", "snapshot_handler": "SnapshotHandler",
           "server_state_handler": "ServerStateHandler", "establish_handler": "EstablishHandler",
           "following_handler": "FollowingHandler", "replication_handler": "ReplicationHandler",
           "try_leader_handler": "LeaderHandler", "leader_handler": "LeaderHandler"}
LEADER = "eng.leader.as_mut().map(|x| &mut **x).expect(\"a leader\")"

def field_expr(f, ty):
    if f == "leader_vote":
        return "&__leader_vote"
    if f == "leader" and "Leader<" in ty and "LeaderState" not in ty:
        return LEADER
    return ("&mut " if ty.startswith("&mut") else "&") + "eng." + f

def engine_args(h):
    return ", ".join(field_expr(f, ty) for f, ty in to3.HANDLERS[h][1])

def literal(h):
    fields = ", ".join(f"{f}: {field_expr(f, ty)}" for f, ty in to3.HANDLERS[h][1])
    return f"{h} {{ {fields} }}"

def call_end(text, i):
    """index just past the `)` closing the call whose `(` is at text[i]"""
    d = 0
    for k in range(i, len(text)):
        if text[k] == "(": d += 1
        elif text[k] == ")":
            d -= 1
            if d == 0: return k + 1
    raise ValueError("unbalanced call")

GETTER_CALL = re.compile(r"\beng\.(" + "|".join(GETTERS) + r")\(\)\??\s*\.([a-z_0-9]+)\(")
def handler_calls(text, counts):
    # 1. bound handlers
    for m in list(re.finditer(r"^(\s*)let (?:mut )?(\w+) = eng\.(" + "|".join(GETTERS) + r")\(\)\??;\n", text, flags=re.M)):
        ind, var, g = m.group(1), m.group(2), m.group(3); h = GETTERS[g]
        pre = f"{ind}let __leader_vote = eng.following_leader_vote();\n" if h == "FollowingHandler" else ""
        text = text.replace(m.group(0), f"{pre}{ind}let mut {var} = {literal(h)};\n", 1)
        text = re.sub(r"\b" + var + r"\.([a-z_0-9]+)\(", lambda mm: f"{h}::{mm.group(1)}({to3.carrier_args(var, h)}, ", text)
        counts["handler call form (TO3/TO4)"] = counts.get("handler call form (TO3/TO4)", 0) + 1
    # 2. calls through a getter
    while True:
        m = GETTER_CALL.search(text)
        if not m: break
        g, meth = m.group(1), m.group(2); h = GETTERS[g]
        open_i = m.end() - 1; end = call_end(text, open_i)
        args = text[open_i + 1:end - 1]
        call = f"{h}::{meth}({engine_args(h)}" + (f", {args})" if args.strip() else ")")
        if h == "FollowingHandler":
            call = "{ let __leader_vote = eng.following_leader_vote(); " + call + " }"
        text = text[:m.start()] + call + text[end:]
        counts["handler call form (TO3/TO4)"] = counts.get("handler call form (TO3/TO4)", 0) + 1
    text = re.sub(r", \)", ")", text)
    return text

HANDLER_USES = "".join(f"#[allow(unused_imports)]\nuse crate::ports::openraft::engine::handler::{to3.HANDLERS[h][0].split('/')[2]}::{h};\n"
                       for h in sorted(to3.HANDLERS))

# Test-side rewrites with no port meaning: `?` in a test is `.unwrap()` (the test fails either way), the
# `anyhow` result type is the driver's, `pretty_assertions` is std's `assert_eq`, openraft's crate-level
# test helpers live in engine/testing.rs.
POST = []   # `anyhow` and `pretty_assertions` are stub crates linked by run.sh

# Tests that cannot run against the port, with the reason (recorded in port-audit §11).
SKIP = {
    "engine/tests/elect_test.rs": ("a second type configuration over openraft's deterministic-RNG runtime (the port has one configuration)",
        ["use openraft_rt::deterministic_rng::DeterministicRng;", "type SeededRuntime", "crate::declare_raft_types!(", "fn run_seeded", "fn seeded_log_id", "fn seeded_engine",
         "fn election_config", "fn reference_timeouts", "fn test_direct_transfer_and_pre_vote_campaigns_resample_timeout",
         "fn test_tied_initial_samples_can_diverge_after_resampling", "fn test_successful_pre_vote_resamples_the_real_campaign"]),
    "engine/log_id_list_test.rs": ("the async storage helper `get_key_log_ids` and its mock log reader (outside the port)",
        ["use crate::RaftLogReader;", "struct MockLogReader", "impl MockLogReader", "impl RaftLogReader<UTConfig> for MockLogReader"]
        + ["fn test_get_key_log_ids_" + s for s in ["single_log", "all_same_leader", "two_adjacent_leaders", "case_aac", "case_acc", "case_abc", "many_same_leader", "three_leaders", "long_same_leader"]]),
}
SKIP_FILES = {
    "raft_state/tests/forward_to_leader_test.rs": "a second type configuration with u64 nodes (the port's node type is `EmptyNode`)",
    "quorum_set/progress/vec_progress/vec_progress_test.rs": "quorum-set's `QuorumTree` and generic `QuorumSet` impls, removed from the port (T9)",
    "quorum_set/quorum/quorum_set_test.rs": "quorum-set's `QuorumTree`, removed from the port (T9)",
    "quorum_set/quorum/quorum_intersection_test.rs": "quorum-set's `QuorumTree`, removed from the port (T9)",
}

def remove_items(lines, prefixes):
    """drop each top-level item starting with one of `prefixes` (with its attributes and doc comments)"""
    out = list(lines); n = 0
    for pre in prefixes:
        i = next((k for k, l in enumerate(out) if l.startswith(pre) or l.startswith("pub " + pre) or l.startswith("pub(crate) " + pre)), None)
        assert i is not None, pre
        s = i
        while s > 0 and (out[s - 1].startswith("#[") or out[s - 1].startswith("///")):
            s -= 1
        if out[i].rstrip().endswith(";"):
            e = i
        else:
            # a macro invocation's extent is its parentheses; any other item's, its braces (the
            # signature may span lines, with a `where`)
            opener = "(" if pre.rstrip().endswith("(") else "{"
            closer = "}" if opener == "{" else ")"
            e = i
            while opener not in out[e]:
                e += 1
            d = 0; started = False
            while True:
                for c in out[e]:
                    if c == opener: d += 1; started = True
                    elif c == closer: d -= 1
                if started and d == 0: break
                e += 1
        del out[s:e + 1]; n += 1
    return out, n

def generate(dest):
    origin, rel = origin_of(dest)
    if rel == "engine/testing.rs":
        return TESTING, {}
    prel = os.path.relpath(dest, PORT)
    if prel in SKIP_FILES:
        return f"#![verifier::external]\n// [O6] Not run against the port: {SKIP_FILES[prel]}.\n", {}
    src = os.path.join(seedmod.ORIG[origin], rel)
    if not os.path.exists(src):
        return None, {}
    counts = {}
    lines = open(src).read().split("\n")
    if prel in SKIP:
        lines, n = remove_items(lines, SKIP[prel][1])
        counts["test item not run (" + SKIP[prel][0] + ")"] = n
    out = []
    for l in lines:
        for rx, rep in PRE:
            l2 = rx.sub(rep, l)
            if l2 != l:
                counts["test configuration -> C"] = counts.get("test configuration -> C", 0) + 1
                l = l2
        if l.strip() == "" and lines and False:
            pass
        out.append(l)
    out = seedmod.transform(out, origin, counts)
    if origin == "openraft":
        out = seedmod.erase_valid(out, counts)
    text = "\n".join(out)
    text = handler_calls(text, counts)
    text = seedmod.test_call_forms(text, counts)
    text = seedmod.TEST_GLUE_MACRO.sub(r"\1!", text).replace(".unwrap_glue()", ".unwrap()").replace(".expect_glue(", ".expect(")
    for rx, rep in POST:
        text = rx.sub(rep, text)
    header = f"// [O6] Generated by scripts/port_openraft_tests.py from {origin}:{rel}; not verified.\n"
    tl = text.split("\n"); k = 0
    while k < len(tl) and (tl[k].startswith("//!") or tl[k].startswith("#![")):
        k += 1
    # test code is external to Verus (the module is declared inside a `verus!` block)
    return "\n".join(tl[:k] + ["#![verifier::external]", header + HANDLER_USES.rstrip("\n")] + tl[k:]), counts

def main():
    targets = [l.strip() for l in open(TARGETS) if l.strip() and not l.startswith("#")]
    missing = []
    for t in targets:
        dest = os.path.join(ROOT, t)
        body, counts = generate(dest)
        if body is None:
            missing.append(t); continue
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        open(dest, "w").write(body if body.endswith("\n") else body + "\n")
    print(f"{len(targets) - len(missing)} test files written; no original for: {missing}")

if __name__ == "__main__":
    main()
