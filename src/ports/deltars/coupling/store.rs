//! [DL2] The object store's history as ghost state (coupling.md §1, §4): the bytes of versions 0..n, and the writer's
//! transaction id. Calls that touch the store take the view by `&mut`; each lets the history grow by entries that are
//! not this transaction's, except where the call itself puts.
use crate::ports::deltars::shims::bytes::Bytes;
use crate::protocol::ghost_log_handle::GHist;
use crate::protocol::ghost_log_io::IoRec; // [DL8]
use vstd::prelude::*;

verus! {

/// The transaction id a commit's bytes carry (`commitInfo.txnId`; host view). `CommitData::new` puts a fresh one per
/// transaction (D1's fix, host part), and rewriting `num_retries` keeps it.
pub uninterp spec fn owner(b: Bytes) -> int;

pub struct StoreView {
    /// The bytes of versions 0..h.len(), as this writer last learned them (a prefix of the store's).
    /// [DL7-4] A grow-only history behind its handle: verified code cannot rewrite it; the store's shims extend it.
    pub h: Tracked<GHist<Bytes>>,
    /// This writer's transaction.
    pub me: Ghost<int>,
    /// [3c] The PUTs this writer issued, in order: the history it knew below the version it put (the version is that
    /// prefix's length), and the bytes. A PUT may still land after the call that issued it returned (a request
    /// delayed in the network); the record is what the composition reads (IOMatch, the output half).
    /// [DL8, A24] An I/O record: extended by the `put_opts` shim only, as the request crosses
    /// (`scripts/io_boundary_lint.py`).
    pub puts: Tracked<IoRec<(Seq<Bytes>, Bytes)>>,
    /// [DL8, A24] The store's answers, as they crossed, each with the history the writer knows after it (the receive
    /// record, delta-rs/roadmap.md §10.3 (A)): extended by the store's shims (`read_commit_entry`, the snapshot's
    /// `try_new` and `update`, `put_opts`) and the entry (`into_future_entry`, the snapshot read before it) only.
    pub recvd: Tracked<IoRec<SAns>>,
}

/// [DL8] What the store answered, as it crossed into the writer.
pub enum SAnswer {
    /// The history the transaction was prepared against: the host read it before the commit.
    Snapshot,
    /// `read_commit_entry(v)`: the version's bytes, or none (an absent version, or an error).
    Read { v: int, got: Option<Bytes> },
    /// The snapshot's `try_new` / `update` to version `v` (the latest if none): the store's versions replayed.
    Replay { v: Option<int> },
    /// A put's answer: it landed, or the version was taken, or neither (an error).
    Put { v: int, landed: bool, taken: bool },
    /// [A26] `get_latest_version(from)`: the listing's answer, a version at or above `from`, or none (an error). It
    /// tells the writer nothing of the history (the view is as it was).
    List { from: int, got: Option<int> },
}

/// [DL8] One answer of the store, and the history the writer knows after it: its reading as the spec's message (the
/// store handed the writer that prefix, `Hist`).
pub struct SAns {
    pub answer: SAnswer,
    pub known: Seq<Bytes>,
}

/// [DL8] The view is what the last answer told.
pub open spec fn rx_known(sv: StoreView) -> bool {
    sv.recvd@@.len() > 0 && sv.recvd@@.last().known == sv.h@@
}

/// [DL8] From `old` to `new` the receive record only grew, and the view is the last answer's.
pub open spec fn rx_grows(old: StoreView, new: StoreView) -> bool {
    old.recvd@@.is_prefix_of(new.recvd@@) && rx_known(new)
}

/// [DL8] Growth of the receive record is transitive.
pub proof fn lemma_rx_trans(a: StoreView, b: StoreView, c: StoreView)
    requires rx_grows(a, b), rx_grows(b, c),
    ensures rx_grows(a, c),
{
    assert forall|i: int| 0 <= i < a.recvd@@.len() implies a.recvd@@[i] == #[trigger] c.recvd@@[i] by {
        assert(b.recvd@@[i] == a.recvd@@[i]);
    }
}

/// [DL8] An answer adds one to the record and leaves the view the answer's.
pub proof fn lemma_rx_cross(a: StoreView, b: StoreView, x: SAns)
    requires b.recvd@@ == a.recvd@@.push(x), x.known == b.h@@,
    ensures rx_grows(a, b),
{
    assert(a.recvd@@.is_prefix_of(b.recvd@@)) by {
        assert forall|i: int| 0 <= i < a.recvd@@.len() implies a.recvd@@[i] == #[trigger] b.recvd@@[i] by {}
    }
}

impl StoreView {
    /// A fresh view: the history the transaction was prepared against and the transaction's id, with empty records.
    /// [DL8-3] Called by the real entry (`PreparedCommit::into_future_entry`) only, whose host contract (`entry_ok`)
    /// names `h0`; the entry then crosses the snapshot's answer.
    pub fn new(Ghost(h0): Ghost<Seq<Bytes>>, Ghost(me): Ghost<int>) -> (r: Self)
        ensures
            r.h@@ == h0, r.me@ == me,
            r.puts@@ == Seq::<(Seq<Bytes>, Bytes)>::empty(),
            r.recvd@@ == Seq::<SAns>::empty(),
    {
        let tracked h: GHist<Bytes> = GHist::new(h0);
        let tracked puts: IoRec<(Seq<Bytes>, Bytes)> = IoRec::new(); // [DL8]
        let tracked recvd: IoRec<SAns> = IoRec::new(); // [DL8]
        StoreView { h: Tracked(h), me: Ghost(me), puts: Tracked(puts), recvd: Tracked(recvd) }
    }
}

/// No version of `h` is `me`'s.
pub open spec fn absent(h: Seq<Bytes>, me: int) -> bool {
    forall|k: int| 0 <= k < h.len() ==> owner(#[trigger] h[k]) != me
}

/// Version `v` of `h` is `me`'s, and no other is.
pub open spec fn mine_at(h: Seq<Bytes>, me: int, v: int) -> bool {
    &&& 0 <= v < h.len()
    &&& owner(h[v]) == me
    &&& forall|k: int| 0 <= k < h.len() && owner(#[trigger] h[k]) == me ==> k == v
}

/// `new` is `old` grown by other writers' entries, and by `me`'s only at `put`, with bytes `b`.
pub open spec fn grows_except(old: StoreView, new: StoreView, put: Option<(int, Bytes)>) -> bool {
    &&& view_grows(old, new, put)
    // [3c] a put is recorded with the history below its version
    &&& new.puts@@ == (match put {
        Some((v, b)) => old.puts@@.push((old.h@@.take(v), b)),
        None => old.puts@@,
    })
}

/// [DL8] The view part of `grows_except`: what the store's answer tells the writer (the trusted host calls' contract;
/// the send record is the wrapper's).
pub open spec fn view_grows(old: StoreView, new: StoreView, put: Option<(int, Bytes)>) -> bool {
    &&& new.me@ == old.me@
    &&& old.h@@.is_prefix_of(new.h@@)
    &&& forall|k: int| 0 <= k < old.h@@.len() ==> #[trigger] new.h@@[k] == old.h@@[k]
    &&& forall|k: int| old.h@@.len() <= k < new.h@@.len() && owner(#[trigger] new.h@@[k]) == old.me@ ==>
            (put matches Some((v, b)) && k == v && new.h@@[k] == b)
}

/// Growth by other writers after a put keeps the put's account.
pub proof fn lemma_grows_trans(a: StoreView, b: StoreView, c: StoreView, put: Option<(int, Bytes)>)
    requires
        grows_except(a, b, put),
        grows_except(b, c, None),
    ensures
        grows_except(a, c, put),
{
    assert forall|k: int| a.h@@.len() <= k < c.h@@.len() && owner(#[trigger] c.h@@[k]) == a.me@ implies
        (put matches Some((v, x)) && k == v && c.h@@[k] == x) by {
        if k < b.h@@.len() {
            assert(c.h@@[k] == b.h@@[k]);
        }
    }
}

/// After a put at `v`, if version `v` is `me`'s then `me` is there only (the put landed; the bytes may be another
/// attempt's of the same transaction, which `own_entry` cannot tell apart and need not).
pub proof fn lemma_landed(old: StoreView, new: StoreView, v: int, b: Bytes)
    requires
        grows_except(old, new, Some((v, b))),
        absent(old.h@@, old.me@),
        0 <= v < new.h@@.len(),
        owner(new.h@@[v]) == old.me@,
    ensures
        mine_at(new.h@@, new.me@, v),
{
    assert forall|k: int| 0 <= k < new.h@@.len() && owner(#[trigger] new.h@@[k]) == new.me@ implies k == v by {
        if k < old.h@@.len() {
            assert(new.h@@[k] == old.h@@[k]);
        }
    }
}

/// After a put at `v` that did not land as `me`'s (version `v` is another's), `me` is still nowhere.
pub proof fn lemma_not_landed(old: StoreView, new: StoreView, v: int, b: Bytes)
    requires
        grows_except(old, new, Some((v, b))),
        absent(old.h@@, old.me@),
        0 <= v < new.h@@.len(),
        owner(new.h@@[v]) != old.me@,
    ensures
        absent(new.h@@, new.me@),
{
    assert forall|k: int| 0 <= k < new.h@@.len() implies owner(#[trigger] new.h@@[k]) != new.me@ by {
        if k < old.h@@.len() {
            assert(new.h@@[k] == old.h@@[k]);
        }
    }
}

/// Growth composes, and keeps `me` absent when no put of `me`'s is involved.
pub proof fn lemma_grows_absent(a: StoreView, b: StoreView)
    requires
        grows_except(a, b, None),
        absent(a.h@@, a.me@),
    ensures
        absent(b.h@@, b.me@),
{
    assert forall|k: int| 0 <= k < b.h@@.len() implies owner(#[trigger] b.h@@[k]) != b.me@ by {
        if k < a.h@@.len() {
            assert(b.h@@[k] == a.h@@[k]);
        }
    }
}

} // verus!
