# [O4] The ghost log and the coupling (docs/ghost-log/openraft/coupling.md). The instrumentation of the
# seeded files: pure additions (ghost fields, ghost-op calls, proof blocks, requires/ensures), checked
# by the diff-2 lint. The table runs last, after TO3 and the loop marks, so its entries match the final
# text; the lifted carrier's entries are keyed ("openraft-lift", <dest>). Exact-text entries
# (old, new, label[, count]), as in the O3 table.
L_GHOST = "O4 ghost state (a ghost field and its initialization: a pure addition)"

GS = "crate::ports::openraft::coupling::gstate::GhostState"

O4 = {
    ("openraft", "raft_state/mod.rs"): [
        ("    pub progress_id_gen: SharedIdGenerator,\n}\n",
         "    pub progress_id_gen: SharedIdGenerator,\n\n"
         "    /// [O4] The ghost state: the ghost log, the shadow log and the spec's records (coupling.md §1).\n"
         f"    pub gs: {GS},\n}}\n", L_GHOST),
        ("            progress_id_gen: Default::default(),\n        }\n",
         f"            progress_id_gen: Default::default(),\n            gs: {GS}::new(),   // [O4]\n        }}\n", L_GHOST),
    ],
}


def apply(out, key, counts):
    """Applies the O4 entries of `key` to the lines `out` (exact text; the count must match)."""
    if key not in O4:
        return out
    text = "\n".join(out)
    for entry in O4[key]:
        a, b, label = entry[:3]
        want = entry[3] if len(entry) > 3 else 1
        n = text.count(a)
        if n != want:
            first = a.split("\n")[0].strip()
            k = text.find(first)
            ctx = text[max(0, k - 300):k + 600] if k >= 0 else "(first line not found)"
            raise AssertionError(f"{key}: expected {want} match(es), found {n}:\n{a}\n--- context ---\n{ctx}")
        text = text.replace(a, b)
        counts[label] = counts.get(label, 0) + n
    return text.split("\n")
