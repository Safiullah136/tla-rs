//! [DL3] P3, serializable writes, at the level of content (docs/ghost-log/delta-rs/spec.md §4).
//!
//! Files hold rows (`row_of(x, f)`, fixed: data files are immutable), and the table's content after n versions is the
//! rows of its live files (`in_content`). Two contracts tie rows to the protocol's file-level rules:
//! - `reorg_ok`: a commit's part without `dataChange` only moves rows. The rows of its Removes without `dataChange`
//!   are those of its Adds without `dataChange` (PROTOCOL.md: such actions do not change the table's data; OPTIMIZE).
//! - `covers`: a transaction's read predicate, as a file set, contains every file of the log that holds a row it
//!   selects. This is DataFusion's pruning soundness: a file whose statistics rule the predicate out holds no
//!   selected row.
//!
//! Proved, for every committed transaction t with read version r and version v, from the spec's invariant:
//! - **Serializable** (`theorem_p3`): every row t's predicate selects (every row, if it read the whole table) is in
//!   the content at r+1 iff it is at v. So t computed on what the table holds just before its own commit, and the
//!   metadata did not change either.
//! - **WriteSerializable**: the same, except rows that blind appends committed in r+1..v-1 added. Spark's relaxation:
//!   a blind append read nothing, so it can move after t.
//! - **Snapshot isolation**, for the transactions that change no data (OPTIMIZE; `theorem_p3_si`): its own commit
//!   leaves the content unchanged.
//!
//! The protocol in force may change between r+1 and v: a protocol upgrade t supports passes the checks, as in
//! Spark. P4 covers it (`safety.rs`).
use vstd::prelude::*;

use super::model::*;
use super::safety::*;
use super::live::*;
use super::model;

verus! {

/// Row x is in file f.
pub uninterp spec fn row_of(x: int, f: int) -> bool;

/// Row x is in the table after n versions: a live file holds it.
pub open spec fn in_content(log: Seq<Commit>, n: int, x: int) -> bool {
    exists|f: int| #![trigger row_of(x, f)] live(log, n).contains(f) && row_of(x, f)
}

/// Row x leaves through a Remove of `c` without dataChange.
pub open spec fn moved_out(c: Commit, x: int) -> bool {
    exists|f: int| #![trigger row_of(x, f)] c.removes.contains_key(f) && !c.removes[f] && row_of(x, f)
}

/// Row x arrives through an Add of `c` without dataChange.
pub open spec fn moved_in(c: Commit, x: int) -> bool {
    exists|g: int| #![trigger row_of(x, g)] c.adds.contains_key(g) && !c.adds[g] && row_of(x, g)
}

/// The writer contract of the actions without dataChange: they move rows, they do not change them.
pub open spec fn reorg_ok(c: Commit) -> bool {
    forall|x: int| #![trigger moved_out(c, x)] #![trigger moved_in(c, x)] moved_out(c, x) <==> moved_in(c, x)
}

/// The predicate contract: t's file extension contains every file of the log holding a row `sel` selects.
pub open spec fn covers(log: Seq<Commit>, t: Txn, sel: spec_fn(int) -> bool) -> bool {
    forall|k: int, g: int, x: int|
        0 <= k < log.len() && #[trigger] log[k].adds.contains_key(g) && #[trigger] row_of(x, g) && sel(x) ==> t.pred.contains(g)
}

/// Row x was added by a blind append in versions a..b-1.
pub open spec fn blind_added(log: Seq<Commit>, a: int, b: int, x: int) -> bool {
    exists|j: int, g: int| #![trigger log[j].adds.contains_key(g), row_of(x, g)]
        a <= j < b && log[j].blind && log[j].adds.contains_key(g) && row_of(x, g)
}

/// The rows t observes, for P3 at version i: those its predicate selects (all, if it read the whole table), except,
/// under WriteSerializable, those blind appends after its read added.
pub open spec fn observed(log: Seq<Commit>, t: Txn, sel: spec_fn(int) -> bool, i: int, x: int) -> bool {
    &&& (t.whole || sel(x))
    &&& !(t.iso == Iso::WriteSerializable && t.meta is None && blind_added(log, t.read + 1, i, x))
}

/// One version's effect on the live files.
pub proof fn lemma_live_step(log: Seq<Commit>, k: int, f: int)
    requires
        0 <= k < log.len(),
    ensures
        live(log, k + 1).contains(f) <==> ((live(log, k).contains(f) && !log[k].removes.contains_key(f)) || log[k].adds.contains_key(f)),
{
}

/// The induction of P3: for a row t observes, presence in the content does not change from r+1 to k <= i.
pub proof fn lemma_p3_upto(log: Seq<Commit>, t: Txn, sel: spec_fn(int) -> bool, i: int, k: int, x: int)
    requires
        0 <= t.read + 1 <= k <= i < log.len(),
        no_conflict(log.take(i), t),
        forall|j: int| 0 <= j < log.len() ==> #[trigger] reorg_ok(log[j]),
        !t.whole ==> covers(log, t, sel),
        t.iso != Iso::SnapshotIsolation,
        observed(log, t, sel, i, x),
    ensures
        in_content(log, t.read + 1, x) <==> in_content(log, k, x),
    decreases k,
{
    if k > t.read + 1 {
        lemma_p3_upto(log, t, sel, i, k - 1, x);
        let u = k - 1;
        let w = log[u];
        let li = log.take(i);
        assert(li[u] == w);
        assert(!conflict(li, t, li[u]));
        lemma_live_take(log, i, t.read + 1);
        assert(reads(li, t) == reads(log, t));
        assert(reorg_ok(w));
        // into the content at k
        if in_content(log, u, x) {
            let f = choose|f: int| #![trigger row_of(x, f)] live(log, u).contains(f) && row_of(x, f);
            lemma_live_step(log, u, f);
            if w.removes.contains_key(f) {
                if w.removes[f] {
                    // a Remove with dataChange of a file holding x: t read that file, and conflicts
                    assert(data_change(w.removes).contains(f));
                    if !t.whole {
                        lemma_live_added(log, u, f);
                        let j0 = choose|j0: int| 0 <= j0 < u && j0 < log.len() && (#[trigger] log[j0]).adds.contains_key(f);
                        assert(log[j0].adds.contains_key(f) && row_of(x, f) && sel(x));
                        assert(t.pred.contains(f));
                        if !live(log, t.read + 1).contains(f) {
                            lemma_live_readded(log, t.read + 1, u, f);
                            let j = choose|j: int| t.read + 1 <= j < u && (#[trigger] log[j]).adds.contains_key(f);
                            assert(li[j] == log[j]);
                            assert(!conflict(li, t, li[j]));
                            if !(t.iso == Iso::WriteSerializable && t.meta is None && log[j].blind) {
                                assert(added_to_check(t, log[j]).contains(f));
                            } else {
                                assert(blind_added(log, t.read + 1, i, x));
                            }
                        }
                        assert(reads(log, t).contains(f));
                    }
                } else {
                    // moved: the rows are in an Add of the same version
                    assert(moved_out(w, x));
                    assert(moved_in(w, x));
                    let g = choose|g: int| #![trigger row_of(x, g)] w.adds.contains_key(g) && !w.adds[g] && row_of(x, g);
                    lemma_live_step(log, u, g);
                }
            }
        }
        // back from the content at k
        if in_content(log, k, x) {
            let g = choose|g: int| #![trigger row_of(x, g)] live(log, k).contains(g) && row_of(x, g);
            lemma_live_step(log, u, g);
            if w.adds.contains_key(g) {
                // a file added after t's read holding a row t observes: t checked it
                if !(t.iso == Iso::WriteSerializable && t.meta is None && w.blind) {
                    assert(added_to_check(t, w).contains(g));
                    if !t.whole {
                        assert(t.pred.contains(g));
                    }
                } else {
                    assert(blind_added(log, t.read + 1, i, x));
                }
            }
        }
    }
}

/// No version in a..b carries Metadata: the metadata in force is the same.
pub proof fn lemma_meta_at_same(log: Seq<Commit>, a: int, b: int)
    requires
        0 <= a <= b <= log.len(),
        forall|j: int| a <= j < b ==> (#[trigger] log[j]).meta is None,
    ensures
        meta_at(log, b) == meta_at(log, a),
    decreases b - a,
{
    if b > a {
        lemma_meta_at_same(log, a, b - 1);
    }
}

/// P3, Serializable and WriteSerializable: the rows a committed transaction observes are the same at its read
/// version and just before its own version, and so is the metadata.
pub proof fn theorem_p3(s: State, i: int, sel: spec_fn(int) -> bool)
    requires
        inv(s),
        0 <= i < s.log.len(),
        s.txns[s.log[i].txn].iso != Iso::SnapshotIsolation,
        forall|j: int| 0 <= j < s.log.len() ==> #[trigger] reorg_ok(s.log[j]),
        !s.txns[s.log[i].txn].whole ==> covers(s.log, s.txns[s.log[i].txn], sel),
    ensures
        ({
            let t = s.txns[s.log[i].txn];
            &&& forall|x: int| #[trigger] observed(s.log, t, sel, i, x) ==>
                    (in_content(s.log, t.read + 1, x) <==> in_content(s.log, i, x))
            &&& meta_at(s.log, t.read + 1) == meta_at(s.log, i)
        }),
{
    let t = s.txns[s.log[i].txn];
    assert(s.txns.contains_key(s.log[i].txn));
    assert(txn_inv(s, t));
    assert(no_conflict(s.log.take(i), t));
    assert(t.read < i);
    assert forall|x: int| #[trigger] observed(s.log, t, sel, i, x) implies
        (in_content(s.log, t.read + 1, x) <==> in_content(s.log, i, x)) by {
        lemma_p3_upto(s.log, t, sel, i, i, x);
    }
    assert forall|j: int| t.read + 1 <= j < i implies (#[trigger] s.log[j]).meta is None by {
        assert(s.log.take(i)[j] == s.log[j]);
        assert(!conflict(s.log.take(i), t, s.log.take(i)[j]));
    }
    lemma_meta_at_same(s.log, t.read + 1, i);
}

/// The content step of a commit without data change whose Removes name live files.
pub proof fn lemma_reorg_keeps_content(log: Seq<Commit>, i: int)
    requires
        0 <= i < log.len(),
        reorg_ok(log[i]),
        model::data_change(log[i].adds).is_empty(),
        model::data_change(log[i].removes).is_empty(),
        forall|f: int| #[trigger] log[i].removes.contains_key(f) ==> live(log, i).contains(f),
    ensures
        forall|x: int| in_content(log, i, x) <==> #[trigger] in_content(log, i + 1, x),
{
    let c = log[i];
    assert forall|x: int| in_content(log, i, x) <==> #[trigger] in_content(log, i + 1, x) by {
        if in_content(log, i, x) {
            let f = choose|f: int| #![trigger row_of(x, f)] live(log, i).contains(f) && row_of(x, f);
            lemma_live_step(log, i, f);
            if c.removes.contains_key(f) {
                assert(!model::data_change(c.removes).contains(f));
                assert(moved_out(c, x));
                let g = choose|g: int| #![trigger row_of(x, g)] c.adds.contains_key(g) && !c.adds[g] && row_of(x, g);
                lemma_live_step(log, i, g);
            }
        }
        if in_content(log, i + 1, x) {
            let g = choose|g: int| #![trigger row_of(x, g)] live(log, i + 1).contains(g) && row_of(x, g);
            lemma_live_step(log, i, g);
            if c.adds.contains_key(g) && !(live(log, i).contains(g) && !c.removes.contains_key(g)) {
                assert(!model::data_change(c.adds).contains(g));
                assert(moved_in(c, x));
                let f = choose|f: int| #![trigger row_of(x, f)] c.removes.contains_key(f) && !c.removes[f] && row_of(x, f);
                assert(live(log, i).contains(f));
            }
        }
    }
}

/// P3, snapshot isolation: a transaction that changes no data (the only ones at snapshot isolation, `txn_ok`) leaves
/// the content unchanged by its own commit.
pub proof fn theorem_p3_si(s: State, i: int)
    requires
        inv(s),
        0 <= i < s.log.len(),
        s.txns[s.log[i].txn].iso == Iso::SnapshotIsolation,
        reorg_ok(s.log[i]),
    ensures
        forall|x: int| in_content(s.log, i, x) <==> #[trigger] in_content(s.log, i + 1, x),
{
    let t = s.txns[s.log[i].txn];
    assert(s.txns.contains_key(s.log[i].txn));
    assert(txn_inv(s, t));
    assert(s.log[i] == commit_of(s.log[i].txn, t));
    assert forall|f: int| #[trigger] s.log[i].removes.contains_key(f) implies live(s.log, i).contains(f) by {
        assert(s.log[i].removes.contains_key(f));
    }
    lemma_reorg_keeps_content(s.log, i);
}

} // verus!
