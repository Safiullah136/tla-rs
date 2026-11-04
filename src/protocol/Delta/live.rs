//! [DL2] Lemmas about the live files of a log (model.rs `live`), for the coupling's read coverage
//! (docs/ghost-log/delta-rs/coupling.md §4, step 3b).
use crate::protocol::Delta::model::*;
use vstd::prelude::*;

verus! {

/// The live files after `n` versions depend only on the first `n` versions.
pub proof fn lemma_live_take(log: Seq<Commit>, m: int, n: int)
    requires
        0 <= n <= m <= log.len(),
    ensures
        live(log.take(m), n) == live(log, n),
    decreases n,
{
    if n > 0 {
        lemma_live_take(log, m, n - 1);
        assert(log.take(m)[n - 1] == log[n - 1]);
    }
}

/// A live file was added by some earlier version.
pub proof fn lemma_live_added(log: Seq<Commit>, n: int, f: int)
    requires
        live(log, n).contains(f),
    ensures
        exists|j: int| 0 <= j < n && j < log.len() && (#[trigger] log[j]).adds.contains_key(f),
    decreases n,
{
    if n > 0 && n <= log.len() {
        if !log[n - 1].adds.contains_key(f) {
            lemma_live_added(log, n - 1, f);
        }
    }
}

/// A file that is not live after `b` versions and is live after `k` was added by a version in `b..k`.
pub proof fn lemma_live_readded(log: Seq<Commit>, b: int, k: int, f: int)
    requires
        0 <= b <= k <= log.len(),
        !live(log, b).contains(f),
        live(log, k).contains(f),
    ensures
        exists|j: int| b <= j < k && (#[trigger] log[j]).adds.contains_key(f),
    decreases k - b,
{
    if k > b {
        if !log[k - 1].adds.contains_key(f) {
            lemma_live_readded(log, b, k - 1, f);
        }
    }
}

/// Every Remove of version `k` names a file live after `k - 1` versions (P5b), and its Adds are new.
pub open spec fn entry_ok(log: Seq<Commit>, k: int) -> bool {
    &&& forall|f: int| #[trigger] log[k].removes.contains_key(f) ==> live(log, k).contains(f)
    &&& forall|f: int, j: int| 0 <= j < k && #[trigger] log[k].adds.contains_key(f) ==> !(#[trigger] log[j]).adds.contains_key(f)
}

/// `entry_ok` of version k holds in any prefix that contains it.
pub proof fn lemma_entry_ok_take(log: Seq<Commit>, m: int, k: int)
    requires
        0 <= k < m <= log.len(),
        entry_ok(log, k),
    ensures
        entry_ok(log.take(m), k),
{
    lemma_live_take(log, m, k);
    assert(log.take(m)[k] == log[k]);
    assert forall|f: int, j: int| 0 <= j < k && #[trigger] log.take(m)[k].adds.contains_key(f) implies !(#[trigger] log.take(m)[j]).adds.contains_key(f) by {
        assert(log.take(m)[j] == log[j]);
    }
}

/// In a log whose versions are `entry_ok`, a file live after `a` versions and gone after `b >= a` is removed by no
/// version from `b` on: a second Remove would name a file that is not live, unless the file was added again, and
/// Adds are new.
pub proof fn lemma_removed_once(log: Seq<Commit>, a: int, b: int, k: int, f: int)
    requires
        0 <= a <= b <= k < log.len(),
        forall|i: int| 0 <= i < log.len() ==> entry_ok(log, i),
        live(log, a).contains(f),
        !live(log, b).contains(f),
    ensures
        !log[k].removes.contains_key(f),
{
    if log[k].removes.contains_key(f) {
        assert(entry_ok(log, k));
        assert(live(log, k).contains(f));
        lemma_live_readded(log, b, k, f);
        let j = choose|j: int| b <= j < k && (#[trigger] log[j]).adds.contains_key(f);
        lemma_live_added(log, a, f);
        let j0 = choose|j0: int| 0 <= j0 < a && j0 < log.len() && (#[trigger] log[j0]).adds.contains_key(f);
        assert(entry_ok(log, j));
        assert(!log[j0].adds.contains_key(f));
    }
}

/// A file live after `a` versions that no version in `a..b` removes is live after `b`.
pub proof fn lemma_live_kept(log: Seq<Commit>, t: Txn, a: int, b: int, f: int)
    requires
        0 <= a <= b <= log.len(),
        live(log, a).contains(f),
        t.removes.contains_key(f),
        forall|i: int| t.read + 1 <= i < log.len() ==> !conflict(log, t, #[trigger] log[i]),
        t.read + 1 <= a,
    ensures
        live(log, b).contains(f),
    decreases b - a,
{
    if b > a {
        lemma_live_kept(log, t, a, b - 1, f);
        assert(!conflict(log, t, log[b - 1]));
        assert(!log[b - 1].removes.contains_key(f));
    }
}

} // verus!
