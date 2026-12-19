#!/usr/bin/env python3
"""Verus-subset compatibility probe over raft-rs sources.

Heuristic, line-based counts of constructs the Verus subset rejects or
taxes, bucketed by the treatment channel from the stage-2 roadmap.
"""
import re, sys, os, json

# A root may be given on the command line (used for the Timely port, D1); the
# default is the raft-rs checkout the script was written for. With a given
# root every .rs file under it is listed and the Timely-relevant columns are added.
ROOT = sys.argv[1] if len(sys.argv) > 1 else "raft-rs/src"
EXTRA = len(sys.argv) > 1

CATS = {
    # -- mechanical rewrite (diff-1: combinators -> loops etc.) --
    "iter_chain": re.compile(r"\.(iter|iter_mut|into_iter|drain|windows|chunks)\(\)|\.(map|filter|filter_map|fold|any|all|find|position|take_while|skip_while|flat_map|for_each|max_by|min_by|max_by_key|min_by_key|sum|product|rev|zip|chain|enumerate|count|collect|last|nth|cloned|copied|extend)\b\("),
    # -- logging: hoist/feature-out (diff-1) --
    "slog_macro": re.compile(r"\b(info|debug|warn|error|trace|crit)!\s*\("),
    # -- protobuf boundary: type swap / external_type_spec (diff-1) --
    "protobuf": re.compile(r"\beraftpb\b|\.(get_|set_|mut_|take_|has_|clear_)[a-z_]+\(|::default\(\)"),
    # -- generics/traits: the deep water --
    "generic_trait": re.compile(r"<\s*T\s*:|impl\s*<|dyn\s+[A-Z]|impl\s+[A-Z][A-Za-z]*\s+for|where\s+T"),
    # -- exec obligations (stay, need small proofs) --
    "unwrap_panic": re.compile(r"\.(unwrap|expect)\(|panic!|unreachable!|assert(_eq|_ne)?!"),
    "question_op": re.compile(r"\)\?|\?\s*;|\?\s*$"),
    # -- misc subset friction --
    "closure": re.compile(r"\|[a-z_&, (0-9)]*\|\s"),
    "string_fmt": re.compile(r"format!|to_string\(|String::"),
    "mem_ops": re.compile(r"mem::(take|replace|swap)"),
    "float": re.compile(r"\bf(32|64)\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "sort_search": re.compile(r"\.(sort|sort_by|sort_unstable|binary_search|binary_search_by|dedup|retain|truncate)\b"),
    "vecdeque_btree": re.compile(r"VecDeque|BTreeMap|BTreeSet"),
    "hashmap_set": re.compile(r"HashMap|HashSet"),
    "while_let": re.compile(r"while\s+let\b|loop\s*\{"),
    "slice_range": re.compile(r"\[[a-z_0-9\.\s]*\.\.[a-z_0-9\.\s()]*\]"),
    # -- Timely-specific friction (D1) --
    "smallvec": re.compile(r"\bSmallVec\b"),
    "columnar": re.compile(r"\bcolumnar::|\bVecs<|\bColumnar\b"),
    "rc_refcell": re.compile(r"Rc<RefCell<|\.borrow_mut\(\)|\.borrow\(\)"),
    "binary_heap": re.compile(r"\bBinaryHeap\b"),
    "dyn_trait": re.compile(r"\bdyn\s"),
    "serde_derive": re.compile(r"\bSerialize\b|\bDeserialize\b"),
}

def strip(line):
    # crude comment strip
    i = line.find("//")
    return line[:i] if i >= 0 else line

results = {}
totals = {k: 0 for k in CATS}
loc_total = 0
for dirpath, _, files in os.walk(ROOT):
    for f in sorted(files):
        if not f.endswith(".rs") or "test" in f:
            continue
        path = os.path.join(dirpath, f)
        rel = os.path.relpath(path, ROOT)
        counts = {k: 0 for k in CATS}
        loc = 0
        in_test = 0
        depth = 0
        with open(path) as fh:
            for line in fh:
                s = strip(line)
                if "#[cfg(test)]" in s or "mod tests" in s:
                    in_test = 1
                    test_depth = depth
                depth += s.count("{") - s.count("}")
                if in_test and depth <= test_depth:
                    in_test = 0
                    continue
                if in_test:
                    continue
                if s.strip():
                    loc += 1
                for k, rx in CATS.items():
                    n = len(rx.findall(s))
                    counts[k] += n
                    totals[k] += n
        results[rel] = (loc, counts)
        loc_total += loc

order = ["raft.rs", "raft_log.rs", "log_unstable.rs", "raw_node.rs",
         "tracker.rs", "tracker/progress.rs", "tracker/inflights.rs", "tracker/state.rs",
         "storage.rs", "quorum/majority.rs", "quorum/joint.rs", "quorum.rs",
         "read_only.rs", "confchange/changer.rs", "confchange/restore.rs", "confchange.rs",
         "config.rs", "util.rs", "errors.rs", "status.rs", "lib.rs"]
cols = ["iter_chain", "slog_macro", "protobuf", "generic_trait", "unwrap_panic",
        "question_op", "closure", "sort_search", "vecdeque_btree", "hashmap_set",
        "mem_ops", "string_fmt", "unsafe", "float"]
if EXTRA:
    order = sorted(results)
    cols = ["iter_chain", "closure", "generic_trait", "dyn_trait", "unwrap_panic", "sort_search",
            "vecdeque_btree", "hashmap_set", "mem_ops", "string_fmt", "unsafe", "smallvec",
            "columnar", "rc_refcell", "binary_heap", "serde_derive"]
print(f"{'file':<24}{'loc':>5}" + "".join(f"{c[:9]:>10}" for c in cols))
for rel in order:
    if rel not in results:
        continue
    loc, c = results[rel]
    print(f"{rel:<24}{loc:>5}" + "".join(f"{c[k]:>10}" for k in cols))
print(f"{'TOTAL':<24}{loc_total:>5}" + "".join(f"{totals[k]:>10}" for k in cols))
