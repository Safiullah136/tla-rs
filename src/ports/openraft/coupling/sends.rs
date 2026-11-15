//! [O4-3] The replication streams' messages, recorded eagerly (coupling.md §2.7): while the node leads, after every
//! step that changes its log or its commit index, the ghost log records every AppendEntries a stream or a heartbeat
//! worker could build from the current state, one closed `LSendAppendEntries` segment each.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{LSendAppendEntries, LShareCommit, LSendSnapshot, sent_after};
use crate::protocol::RaftOR::read_index::{read_ctxs, lemma_read_ctxs_contains};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed, log_inv, routed};
use crate::protocol::RaftOR::ghost_log::wf as log_wf;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::raft_state::RaftState;

verus! {

broadcast use crate::ports::openraft::coupling::grows::group_log_grows; // [O11] the step contract's growth, chained


/// The message a stream builds at `prev = i`: an empty component (no entry), or the entry at `i + 1`, carrying the
/// committed position `lc` (coupling.md §2.8: the components carry 0, the commit heartbeats `(0, none, k)` any
/// committed `k`), and the read context `x` (0, or a pending read's: a probe, §2.11); the term and the leader are the
/// leader's.
pub open spec fn ae_msg(s: LState, c: LConstants, i: int, has_entry: bool, lc: int, x: int) -> LRaftMessage {
    LRaftMessage::AppendEntries {
        term: s.current_term,
        leader: c.my_id,
        prev_index: i,
        prev_term: if i > 0 { s.log[i - 1].term } else { 0 },
        entry_term: if has_entry { s.log[i].term } else { 0 },
        value: if has_entry { s.log[i].value } else { 0 },
        entry_change: if has_entry { s.log[i].change } else { LConfChange::NoChange },
        has_entry: has_entry,
        leader_commit: lc,
        read_ctx: x,
    }
}

/// The label of that send.
pub open spec fn ae_label(s: LState, f: int, i: int, has_entry: bool, lc: int, x: int) -> ActionLabel {
    ActionLabel::SendAppendEntries {
        follower: f,
        entry_term: if has_entry { s.log[i].term } else { 0 },
        entry_value: if has_entry { s.log[i].value } else { 0 },
        entry_change: if has_entry { s.log[i].change } else { LConfChange::NoChange },
        prev_log_index: i,
        prev_log_term: if i > 0 { s.log[i - 1].term } else { 0 },
        has_entry: has_entry,
        leader_commit: lc,
        read_ctx: x,
    }
}

/// [O4-7] A context a send may carry: none, or a pending read's (`LSendAppendEntries`'s guard).
pub open spec fn probe_ctx(s: LState, x: int) -> bool {
    x == 0 || read_ctxs(s.pending_reads).contains(x)
}

/// [O4-7] The contexts the eager sends go through: none, then each pending read's.
pub open spec fn pctxs(s: LState) -> Seq<int> {
    Seq::new((s.pending_reads.len() + 1) as nat, |b: int| if b == 0 { 0int } else { s.pending_reads[b - 1].ctx })
}

pub open spec fn cnt(h: bool) -> int { if h { 1 } else { 0 } }

/// `m` was sent to `d`.
pub open spec fn sent_to(log: Seq<Entry>, d: int, m: LRaftMessage) -> bool {
    exists|k: int| #![trigger log[k]] 0 <= k < log.len() && log[k] == Entry::Send(d, m)
}

/// [A20-7] A send of `m` to `d` at or past position `lo`: what a step states of a message it hands out, with `lo`
/// the view's length before the step. Two steps' suffixes do not overlap, so two handed-out messages have two sends.
pub open spec fn sent_from(log: Seq<Entry>, lo: int, d: int, m: LRaftMessage) -> bool {
    exists|k: int| #![trigger log[k]] lo <= k < log.len() && log[k] == Entry::Send(d, m)
}

pub proof fn lemma_sent_from_to(log: Seq<Entry>, lo: int, d: int, m: LRaftMessage)
    requires sent_from(log, lo, d, m), 0 <= lo,
    ensures sent_to(log, d, m),
{
    let k = choose|k: int| #![trigger log[k]] lo <= k < log.len() && log[k] == Entry::Send(d, m);
    assert(log[k] == Entry::Send(d, m));
}

/// [A20-7] It stays so as the log grows, and from any earlier position.
pub proof fn lemma_sent_from_grows(l: Seq<Entry>, lo: int, l2: Seq<Entry>, lo2: int, d: int, m: LRaftMessage)
    requires sent_from(l, lo, d, m), l.is_prefix_of(l2), lo2 <= lo, 0 <= lo,
    ensures sent_from(l2, lo2, d, m),
{
    let k = choose|k: int| #![trigger l[k]] lo <= k < l.len() && l[k] == Entry::Send(d, m);
    assert(l2[k] == l[k]);
}

/// [A20-7] A send stays recorded as the log grows.
pub proof fn lemma_sent_to_grows(l: Seq<Entry>, l2: Seq<Entry>, d: int, m: LRaftMessage)
    requires sent_to(l, d, m), l.is_prefix_of(l2),
    ensures sent_to(l2, d, m),
{
    let k = choose|k: int| #![trigger l[k]] 0 <= k < l.len() && l[k] == Entry::Send(d, m);
    assert(l2[k] == l[k]);
}

/// The fields of the state a stream's message depends on.
pub open spec fn same_msgs(s: LState, t: LState) -> bool {
    &&& s.current_term == t.current_term
    &&& s.log == t.log
    &&& s.commit_index == t.commit_index
    &&& forall|x: int| #[trigger] read_ctxs(t.pending_reads).contains(x) ==> read_ctxs(s.pending_reads).contains(x)   // [O4-7] no new probe context
}

/// E1 for the streams: while leading, every component a stream could build from the current state (commit 0), and
/// every commit heartbeat `(0, none, k)` for a committed `k`, was sent.
pub open spec fn sends_ok(log: Seq<Entry>, c: LConstants) -> bool {
    let s = replay(log);
    s.role is Leader ==> {
        &&& forall|f: int, i: int, h: bool, x: int| #![trigger sent_to(log, f, ae_msg(s, c, i, h, 0, x))]
                c.servers.contains(f) && f != c.my_id && 0 <= i && i + cnt(h) <= s.log.len() && probe_ctx(s, x) ==> sent_to(log, f, ae_msg(s, c, i, h, 0, x))
        &&& forall|f: int, k: int, x: int| #![trigger sent_to(log, f, ae_msg(s, c, 0, false, k, x))]
                c.servers.contains(f) && f != c.my_id && 0 <= k <= s.commit_index && probe_ctx(s, x) ==> sent_to(log, f, ae_msg(s, c, 0, false, k, x))
        // [O4-4 (d)] every committed position shared (a broadcast: `LShareCommit`), for a receiver's `LLearnCommit`
        &&& forall|k: int| #![trigger sent_to(log, 0, ci_msg(s, k))] 0 <= k <= s.commit_index ==> sent_to(log, 0, ci_msg(s, k))
        // [O4-5] every committed prefix sent to every follower as a snapshot (`LSendSnapshot`)
        &&& forall|f: int, k: int| #![trigger sent_to(log, f, snap_spec_msg(s, k))]
                c.servers.contains(f) && f != c.my_id && 1 <= k <= s.commit_index ==> sent_to(log, f, snap_spec_msg(s, k))
    }
}

/// [O4-5] The snapshot of the first `k` entries (`LSendSnapshot`'s message).
pub open spec fn snap_spec_msg(s: LState, k: int) -> LRaftMessage {
    LRaftMessage::Snapshot { term: s.current_term, index: k, snap_term: s.log[k - 1].term, prefix: s.log.take(k) }
}

/// [O4-5] One snapshot send.
pub open spec fn snap_send_seg(l: Seq<Entry>, c: LConstants, f: int, k: int) -> Seq<Entry> {
    let s = replay(l);
    segment(l, Entry::Tick, seq![(LogField::SentLen, LogValue::VInt(sent_after(s, k)))], seq![(f, snap_spec_msg(s, k))],
        ActionLabel::SendSnapshot { follower: f, snap_index: k })
}

/// [O4-5] Follower `f`'s snapshots at `1..=k`.
pub open spec fn sflog(l: Seq<Entry>, c: LConstants, f: int, k: int) -> Seq<Entry>
    decreases k,
{
    if k <= 0 { l } else { snap_send_seg(sflog(l, c, f, k - 1), c, f, k) }
}

/// [O4-5] The first `a` followers' snapshots at every committed position.
pub open spec fn slog(l: Seq<Entry>, c: LConstants, fs: Seq<int>, a: int) -> Seq<Entry>
    decreases a,
{
    if a <= 0 { l } else { sflog(slog(l, c, fs, a - 1), c, fs[a - 1], replay(l).commit_index) }
}

/// [O4-4 (d)] The share of the committed position `k`: the leader's term, `k`, and its entry's term.
pub open spec fn ci_msg(s: LState, k: int) -> LRaftMessage {
    LRaftMessage::CommitInfo { term: s.current_term, commit: k, commit_term: if k == 0 { 0 } else { s.log[k - 1].term } }
}

/// [O4-4 (d)] One share (a broadcast, recorded to 0 as the campaign's request is).
pub open spec fn share_seg(l: Seq<Entry>, c: LConstants, k: int) -> Seq<Entry> {
    let s = replay(l);
    segment(l, Entry::Tick, Seq::<(LogField, LogValue)>::empty(), seq![(0int, ci_msg(s, k))],
        ActionLabel::ShareCommit { commit: k, commit_term: if k == 0 { 0 } else { s.log[k - 1].term } })
}

/// [O4-4 (d)] The shares of `0..k`.
pub open spec fn clog(l: Seq<Entry>, c: LConstants, k: int) -> Seq<Entry>
    decreases k,
{
    if k <= 0 { l } else { share_seg(clog(l, c, k - 1), c, k - 1) }
}

/// The `k`-th of follower `f`'s `2n + cm + 2` messages: the empty components at `0..=n`, the entries at `0..n`,
/// then the commit heartbeats at `0..=cm`.
pub open spec fn fjob(n: int, cm: int, k: int) -> (int, bool, int) {
    if k <= n { (k, false, 0) } else if k <= 2 * n { (k - n - 1, true, 0) } else { (0, false, k - 2 * n - 1) }
}

pub open spec fn njobs(s: LState) -> int { 2 * s.log.len() + s.commit_index + 2 }

/// One send.
pub open spec fn send_seg(l: Seq<Entry>, c: LConstants, f: int, i: int, h: bool, lc: int, x: int) -> Seq<Entry> {
    let s = replay(l);
    segment(l, Entry::Tick, seq![(LogField::SentLen, LogValue::VInt(sent_after(s, i + cnt(h))))], seq![(f, ae_msg(s, c, i, h, lc, x))], ae_label(s, f, i, h, lc, x))
}

/// The first `k` of follower `f`'s messages.
pub open spec fn flog(l: Seq<Entry>, c: LConstants, f: int, k: int, x: int) -> Seq<Entry>
    decreases k,
{
    if k <= 0 { l } else {
        let lp = flog(l, c, f, k - 1, x);
        let j = fjob(replay(l).log.len() as int, replay(l).commit_index, k - 1);
        send_seg(lp, c, f, j.0, j.1, j.2, x)
    }
}

/// The followers: every server but this one (the servers are `0..N`).
pub open spec fn followers(c: LConstants, nsrv: int) -> Seq<int> {
    Seq::new((nsrv - 1) as nat, |a: int| if a < c.my_id { a } else { a + 1 })
}

/// All messages of the first `a` followers.
pub open spec fn alog(l: Seq<Entry>, c: LConstants, fs: Seq<int>, a: int, x: int) -> Seq<Entry>
    decreases a,
{
    if a <= 0 { l } else {
        let lp = alog(l, c, fs, a - 1, x);
        flog(lp, c, fs[a - 1], njobs(replay(l)), x)
    }
}

/// [O4-7] Every follower's messages with each of the first `d` contexts of `xs`.
pub open spec fn xlog(l: Seq<Entry>, c: LConstants, fs: Seq<int>, xs: Seq<int>, d: int) -> Seq<Entry>
    decreases d,
{
    if d <= 0 { l } else {
        let lp = xlog(l, c, fs, xs, d - 1);
        alog(lp, c, fs, fs.len() as int, xs[d - 1])
    }
}

/// The log layer's invariants, together.
pub open spec fn layer_ok(l: Seq<Entry>, c: LConstants) -> bool {
    &&& log_inv(l, c)
    &&& log_wf(l)
    &&& routed(l)
    &&& fully_closed(l)
    &&& crate::protocol::ghost_log_tickets_bridge::seq_disc::<crate::protocol::RaftOR::ghost_log::RaftOrP>(l)   // [O10-13] the shape the ticket layer reads segments back by
    &&& crate::protocol::ghost_log_tickets_bridge::canonical::<crate::protocol::RaftOR::ghost_log::RaftOrP>(l)
}

pub proof fn lemma_sent_to_prefix(l1: Seq<Entry>, l2: Seq<Entry>, d: int, m: LRaftMessage)
    requires sent_to(l1, d, m), l1.is_prefix_of(l2),
    ensures sent_to(l2, d, m),
{
    let k = choose|k: int| #![trigger l1[k]] 0 <= k < l1.len() && l1[k] == Entry::Send(d, m);
    assert(l2[k] == l1[k]);
}

/// One send keeps the layer's invariants, changes the replay's sent prefix only, and records its message to `f`.
pub proof fn lemma_send_seg(l: Seq<Entry>, c: LConstants, f: int, i: int, h: bool, lc: int, x: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        c.servers.contains(f), f != c.my_id,
        0 <= i, i + cnt(h) <= replay(l).log.len(),
        0 <= lc <= replay(l).commit_index,
        c.conf_eager,   // [O8-3c] a configuration entry carries any committed position (S9 §4e)
        probe_ctx(replay(l), x),
    ensures
        layer_ok(send_seg(l, c, f, i, h, lc, x), c),
        replay(send_seg(l, c, f, i, h, lc, x)) == (LState { sent_len: sent_after(replay(l), i + cnt(h)), ..replay(l) }),
        l.is_prefix_of(send_seg(l, c, f, i, h, lc, x)),
        sent_to(send_seg(l, c, f, i, h, lc, x), f, ae_msg(replay(l), c, i, h, lc, x)),
{
    let s = replay(l);
    let sets = seq![(LogField::SentLen, LogValue::VInt(sent_after(s, i + cnt(h))))];
    let sends = seq![(f, ae_msg(s, c, i, h, lc, x))];
    let label = ae_label(s, f, i, h, lc, x);
    assert(sets.drop_last() =~= Seq::<(LogField, LogValue)>::empty());
    assert(sends.drop_last() =~= Seq::<(int, LRaftMessage)>::empty());
    lemma_apply_sets_empty(s);
    assert(apply_sets(s, sets) == (LState { sent_len: sent_after(s, i + cnt(h)), ..s }));
    assert(send_msgs(sends) =~= seq![ae_msg(s, c, i, h, lc, x)]);
    assert(LSendAppendEntries(s, apply_sets(s, sets), c, f,
        if h { s.log[i].term } else { 0 }, if h { s.log[i].value } else { 0 }, if h { s.log[i].change } else { LConfChange::NoChange },
        i, if i > 0 { s.log[i - 1].term } else { 0 }, h, lc, x, send_msgs(sends)));
    assert(segment_ok(s, c, Entry::Tick, sets, sends, label));
    lemma_segment(l, Entry::Tick, sets, sends, label, c);
    let l2 = send_seg(l, c, f, i, h, lc, x);
    let l1 = push_sets(l.push(Entry::Tick), sets);
    assert(push_sets(l.push(Entry::Tick), Seq::<(LogField, LogValue)>::empty()) == l.push(Entry::Tick));
    assert(push_sends(l1, Seq::<(int, LRaftMessage)>::empty()) == l1);
    assert(l2[l.len() as int + 2] == Entry::Send(f, ae_msg(s, c, i, h, lc, x)));
}

/// [O4-4 (d)] One share keeps the layer's invariants and the replay, and records its message.
pub proof fn lemma_share_seg(l: Seq<Entry>, c: LConstants, k: int)
    requires
        layer_ok(l, c),
        0 <= k <= replay(l).commit_index,
        replay(l).commit_index <= replay(l).log.len(),
    ensures
        layer_ok(share_seg(l, c, k), c),
        replay(share_seg(l, c, k)) == replay(l),
        l.is_prefix_of(share_seg(l, c, k)),
        sent_to(share_seg(l, c, k), 0, ci_msg(replay(l), k)),
{
    let s = replay(l);
    let sets = Seq::<(LogField, LogValue)>::empty();
    let sends = seq![(0int, ci_msg(s, k))];
    let label = ActionLabel::ShareCommit { commit: k, commit_term: if k == 0 { 0 } else { s.log[k - 1].term } };
    assert(sends.drop_last() =~= Seq::<(int, LRaftMessage)>::empty());
    lemma_apply_sets_empty(s);
    assert(send_msgs(sends) =~= seq![ci_msg(s, k)]);
    assert(LShareCommit(s, apply_sets(s, sets), c, k, if k == 0 { 0 } else { s.log[k - 1].term }, send_msgs(sends)));
    assert(segment_ok(s, c, Entry::Tick, sets, sends, label));
    lemma_segment(l, Entry::Tick, sets, sends, label, c);
    let l2 = share_seg(l, c, k);
    let l1 = push_sets(l.push(Entry::Tick), sets);
    assert(push_sets(l.push(Entry::Tick), Seq::<(LogField, LogValue)>::empty()) == l.push(Entry::Tick));
    assert(push_sends(l1, Seq::<(int, LRaftMessage)>::empty()) == l1);
    assert(l2[l.len() as int + 1] == Entry::Send(0int, ci_msg(s, k)));
}

/// [O4-4 (d)] The shares of `0..k`.
pub proof fn lemma_clog(l: Seq<Entry>, c: LConstants, k: int)
    requires
        layer_ok(l, c),
        0 <= k <= replay(l).commit_index + 1,
        replay(l).commit_index <= replay(l).log.len(),
    ensures
        layer_ok(clog(l, c, k), c),
        replay(clog(l, c, k)) == replay(l),
        l.is_prefix_of(clog(l, c, k)),
        forall|j: int| #![trigger ci_msg(replay(l), j)] 0 <= j < k ==> sent_to(clog(l, c, k), 0, ci_msg(replay(l), j)),
    decreases k,
{
    if k <= 0 {
        lemma_prefix_refl(l);
    } else {
        lemma_clog(l, c, k - 1);
        let lp = clog(l, c, k - 1);
        lemma_share_seg(lp, c, k - 1);
        let lk = clog(l, c, k);
        lemma_prefix_trans(l, lp, lk);
        assert forall|j: int| #![trigger ci_msg(replay(l), j)] 0 <= j < k implies sent_to(lk, 0, ci_msg(replay(l), j)) by {
            if j < k - 1 { lemma_sent_to_prefix(lp, lk, 0, ci_msg(replay(l), j)); }
        }
    }
}

/// The messages of job `j` (its shape is in range).
pub open spec fn job_ok(s: LState, j: (int, bool, int)) -> bool {
    &&& 0 <= j.0 && j.0 + cnt(j.1) <= s.log.len()
    &&& 0 <= j.2 <= s.commit_index
}

pub proof fn lemma_fjob_ok(s: LState, k: int)
    requires 0 <= k < njobs(s), 0 <= s.commit_index,
    ensures job_ok(s, fjob(s.log.len() as int, s.commit_index, k)),
{
}

/// Follower `f`'s first `k` messages.
pub proof fn lemma_flog(l: Seq<Entry>, c: LConstants, f: int, k: int, x: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        c.servers.contains(f), f != c.my_id,
        0 <= k <= njobs(replay(l)),
        0 <= replay(l).commit_index,
        c.conf_eager,   // [O8-3c] a configuration entry carries any committed position (S9 §4e)
        probe_ctx(replay(l), x),
    ensures
        layer_ok(flog(l, c, f, k, x), c),
        replay(flog(l, c, f, k, x)) == (LState { sent_len: replay(flog(l, c, f, k, x)).sent_len, ..replay(l) }),
        replay(l).sent_len <= replay(flog(l, c, f, k, x)).sent_len,
        replay(flog(l, c, f, k, x)).sent_len <= replay(l).sent_len || replay(flog(l, c, f, k, x)).sent_len <= replay(l).log.len(),
        k > replay(l).log.len() ==> replay(flog(l, c, f, k, x)).sent_len >= replay(l).log.len(),
        l.is_prefix_of(flog(l, c, f, k, x)),
        forall|j: int| #![trigger fjob(replay(l).log.len() as int, replay(l).commit_index, j)] 0 <= j < k ==>
            sent_to(flog(l, c, f, k, x), f, ae_msg(replay(l), c, fjob(replay(l).log.len() as int, replay(l).commit_index, j).0,
                fjob(replay(l).log.len() as int, replay(l).commit_index, j).1, fjob(replay(l).log.len() as int, replay(l).commit_index, j).2, x)),
    decreases k,
{
    let s0 = replay(l);
    let n = s0.log.len() as int;
    let cm = s0.commit_index;
    if k <= 0 {
        lemma_prefix_refl(l);
    } else {
        lemma_flog(l, c, f, k - 1, x);
        let lp = flog(l, c, f, k - 1, x);
        let sp = replay(lp);
        let j = fjob(n, cm, k - 1);
        lemma_fjob_ok(s0, k - 1);
        assert(ae_msg(sp, c, j.0, j.1, j.2, x) == ae_msg(s0, c, j.0, j.1, j.2, x));
        lemma_send_seg(lp, c, f, j.0, j.1, j.2, x);
        let lk = flog(l, c, f, k, x);
        assert(lk == send_seg(lp, c, f, j.0, j.1, j.2, x));
        lemma_prefix_trans(l, lp, lk);
        assert forall|jj: int| #![trigger fjob(n, cm, jj)] 0 <= jj < k implies
            sent_to(lk, f, ae_msg(s0, c, fjob(n, cm, jj).0, fjob(n, cm, jj).1, fjob(n, cm, jj).2, x)) by {
            if jj < k - 1 {
                lemma_sent_to_prefix(lp, lk, f, ae_msg(s0, c, fjob(n, cm, jj).0, fjob(n, cm, jj).1, fjob(n, cm, jj).2, x));
            }
        }
    }
}

/// The first `a` followers' messages.
pub proof fn lemma_alog(l: Seq<Entry>, c: LConstants, fs: Seq<int>, a: int, x: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        forall|b: int| #![trigger fs[b]] 0 <= b < fs.len() ==> c.servers.contains(fs[b]) && fs[b] != c.my_id,
        0 <= a <= fs.len(),
        0 <= replay(l).commit_index,
        c.conf_eager,   // [O8-3c] a configuration entry carries any committed position (S9 §4e)
        probe_ctx(replay(l), x),
    ensures
        layer_ok(alog(l, c, fs, a, x), c),
        replay(alog(l, c, fs, a, x)) == (LState { sent_len: replay(alog(l, c, fs, a, x)).sent_len, ..replay(l) }),
        replay(l).sent_len <= replay(alog(l, c, fs, a, x)).sent_len,
        replay(alog(l, c, fs, a, x)).sent_len <= replay(l).sent_len || replay(alog(l, c, fs, a, x)).sent_len <= replay(l).log.len(),
        a > 0 ==> replay(alog(l, c, fs, a, x)).sent_len >= replay(l).log.len(),
        l.is_prefix_of(alog(l, c, fs, a, x)),
        forall|b: int, j: int| #![trigger fs[b], fjob(replay(l).log.len() as int, replay(l).commit_index, j)] 0 <= b < a && 0 <= j < njobs(replay(l)) ==>
            sent_to(alog(l, c, fs, a, x), fs[b], ae_msg(replay(l), c, fjob(replay(l).log.len() as int, replay(l).commit_index, j).0,
                fjob(replay(l).log.len() as int, replay(l).commit_index, j).1, fjob(replay(l).log.len() as int, replay(l).commit_index, j).2, x)),
    decreases a,
{
    let s0 = replay(l);
    let n = s0.log.len() as int;
    let cm = s0.commit_index;
    if a <= 0 {
        lemma_prefix_refl(l);
    } else {
        lemma_alog(l, c, fs, a - 1, x);
        let lp = alog(l, c, fs, a - 1, x);
        let sp = replay(lp);
        assert(sp.log.len() == n && sp.commit_index == cm);
        assert(njobs(sp) == njobs(s0));
        lemma_flog(lp, c, fs[a - 1], njobs(s0), x);
        let la = alog(l, c, fs, a, x);
        assert(la == flog(lp, c, fs[a - 1], njobs(s0), x));
        lemma_prefix_trans(l, lp, la);
        assert forall|b: int, j: int| #![trigger fs[b], fjob(n, cm, j)] 0 <= b < a && 0 <= j < njobs(s0) implies
            sent_to(la, fs[b], ae_msg(s0, c, fjob(n, cm, j).0, fjob(n, cm, j).1, fjob(n, cm, j).2, x)) by {
            assert(ae_msg(sp, c, fjob(n, cm, j).0, fjob(n, cm, j).1, fjob(n, cm, j).2, x) == ae_msg(s0, c, fjob(n, cm, j).0, fjob(n, cm, j).1, fjob(n, cm, j).2, x));
            if b < a - 1 {
                lemma_sent_to_prefix(lp, la, fs[b], ae_msg(s0, c, fjob(n, cm, j).0, fjob(n, cm, j).1, fjob(n, cm, j).2, x));
            }
        }
    }
}

/// [O4-7] The messages of every follower, with each of the first `d` contexts.
pub proof fn lemma_xlog(l: Seq<Entry>, c: LConstants, fs: Seq<int>, xs: Seq<int>, d: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        forall|b: int| #![trigger fs[b]] 0 <= b < fs.len() ==> c.servers.contains(fs[b]) && fs[b] != c.my_id,
        0 <= d <= xs.len(),
        forall|e: int| #![trigger xs[e]] 0 <= e < xs.len() ==> probe_ctx(replay(l), xs[e]),
        0 <= replay(l).commit_index,
        c.conf_eager,   // [O8-3c] a configuration entry carries any committed position (S9 §4e)
    ensures
        layer_ok(xlog(l, c, fs, xs, d), c),
        replay(xlog(l, c, fs, xs, d)) == (LState { sent_len: replay(xlog(l, c, fs, xs, d)).sent_len, ..replay(l) }),
        replay(l).sent_len <= replay(xlog(l, c, fs, xs, d)).sent_len,
        replay(xlog(l, c, fs, xs, d)).sent_len <= replay(l).sent_len || replay(xlog(l, c, fs, xs, d)).sent_len <= replay(l).log.len(),
        (d > 0 && fs.len() > 0) ==> replay(xlog(l, c, fs, xs, d)).sent_len >= replay(l).log.len(),
        l.is_prefix_of(xlog(l, c, fs, xs, d)),
        forall|e: int, b: int, j: int| #![trigger xs[e], fs[b], fjob(replay(l).log.len() as int, replay(l).commit_index, j)]
            0 <= e < d && 0 <= b < fs.len() && 0 <= j < njobs(replay(l)) ==>
            sent_to(xlog(l, c, fs, xs, d), fs[b], ae_msg(replay(l), c, fjob(replay(l).log.len() as int, replay(l).commit_index, j).0,
                fjob(replay(l).log.len() as int, replay(l).commit_index, j).1, fjob(replay(l).log.len() as int, replay(l).commit_index, j).2, xs[e])),
    decreases d,
{
    let s0 = replay(l);
    let n = s0.log.len() as int;
    let cm = s0.commit_index;
    if d <= 0 {
        lemma_prefix_refl(l);
    } else {
        lemma_xlog(l, c, fs, xs, d - 1);
        let lp = xlog(l, c, fs, xs, d - 1);
        let sp = replay(lp);
        assert(sp.log.len() == n && sp.commit_index == cm && sp.pending_reads == s0.pending_reads);
        assert(njobs(sp) == njobs(s0));
        assert(probe_ctx(sp, xs[d - 1]));
        lemma_alog(lp, c, fs, fs.len() as int, xs[d - 1]);
        let ld = xlog(l, c, fs, xs, d);
        lemma_prefix_trans(l, lp, ld);
        assert forall|e: int, b: int, j: int| #![trigger xs[e], fs[b], fjob(n, cm, j)]
            0 <= e < d && 0 <= b < fs.len() && 0 <= j < njobs(s0) implies
            sent_to(ld, fs[b], ae_msg(s0, c, fjob(n, cm, j).0, fjob(n, cm, j).1, fjob(n, cm, j).2, xs[e])) by {
            assert(ae_msg(sp, c, fjob(n, cm, j).0, fjob(n, cm, j).1, fjob(n, cm, j).2, xs[e]) == ae_msg(s0, c, fjob(n, cm, j).0, fjob(n, cm, j).1, fjob(n, cm, j).2, xs[e]));
            if e < d - 1 {
                lemma_sent_to_prefix(lp, ld, fs[b], ae_msg(s0, c, fjob(n, cm, j).0, fjob(n, cm, j).1, fjob(n, cm, j).2, xs[e]));
            }
        }
    }
}

/// [O4-5] One snapshot send keeps the layer's invariants and the replay but the sent prefix, and records its message.
pub proof fn lemma_snap_send_seg(l: Seq<Entry>, c: LConstants, f: int, k: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        c.servers.contains(f), f != c.my_id,
        1 <= k <= replay(l).commit_index,
        replay(l).commit_index <= replay(l).log.len(),
    ensures
        layer_ok(snap_send_seg(l, c, f, k), c),
        replay(snap_send_seg(l, c, f, k)) == (LState { sent_len: sent_after(replay(l), k), ..replay(l) }),
        l.is_prefix_of(snap_send_seg(l, c, f, k)),
        sent_to(snap_send_seg(l, c, f, k), f, snap_spec_msg(replay(l), k)),
{
    let s = replay(l);
    let sets = seq![(LogField::SentLen, LogValue::VInt(sent_after(s, k)))];
    let sends = seq![(f, snap_spec_msg(s, k))];
    let label = ActionLabel::SendSnapshot { follower: f, snap_index: k };
    assert(sets.drop_last() =~= Seq::<(LogField, LogValue)>::empty());
    assert(sends.drop_last() =~= Seq::<(int, LRaftMessage)>::empty());
    lemma_apply_sets_empty(s);
    assert(apply_sets(s, sets) == (LState { sent_len: sent_after(s, k), ..s }));
    assert(send_msgs(sends) =~= seq![snap_spec_msg(s, k)]);
    assert(LSendSnapshot(s, apply_sets(s, sets), c, f, k, send_msgs(sends)));
    assert(segment_ok(s, c, Entry::Tick, sets, sends, label));
    lemma_segment(l, Entry::Tick, sets, sends, label, c);
    let l2 = snap_send_seg(l, c, f, k);
    let l1 = push_sets(l.push(Entry::Tick), sets);
    assert(push_sets(l.push(Entry::Tick), Seq::<(LogField, LogValue)>::empty()) == l.push(Entry::Tick));
    assert(push_sends(l1, Seq::<(int, LRaftMessage)>::empty()) == l1);
    assert(l2[l.len() as int + 2] == Entry::Send(f, snap_spec_msg(s, k)));
}

/// [O4-5] Follower `f`'s snapshots at `1..=k`.
pub proof fn lemma_sflog(l: Seq<Entry>, c: LConstants, f: int, k: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        c.servers.contains(f), f != c.my_id,
        0 <= k <= replay(l).commit_index,
        replay(l).commit_index <= replay(l).log.len(),
    ensures
        layer_ok(sflog(l, c, f, k), c),
        replay(sflog(l, c, f, k)) == (LState { sent_len: replay(sflog(l, c, f, k)).sent_len, ..replay(l) }),
        l.is_prefix_of(sflog(l, c, f, k)),
        forall|j: int| #![trigger snap_spec_msg(replay(l), j)] 1 <= j <= k ==> sent_to(sflog(l, c, f, k), f, snap_spec_msg(replay(l), j)),
    decreases k,
{
    let s0 = replay(l);
    if k <= 0 {
        lemma_prefix_refl(l);
    } else {
        lemma_sflog(l, c, f, k - 1);
        let lp = sflog(l, c, f, k - 1);
        let sp = replay(lp);
        assert(snap_spec_msg(sp, k) == snap_spec_msg(s0, k));
        lemma_snap_send_seg(lp, c, f, k);
        let lk = sflog(l, c, f, k);
        lemma_prefix_trans(l, lp, lk);
        assert forall|j: int| #![trigger snap_spec_msg(s0, j)] 1 <= j <= k implies sent_to(lk, f, snap_spec_msg(s0, j)) by {
            if j < k { lemma_sent_to_prefix(lp, lk, f, snap_spec_msg(s0, j)); }
        }
    }
}

/// [O4-5] The first `a` followers' snapshots.
pub proof fn lemma_slog(l: Seq<Entry>, c: LConstants, fs: Seq<int>, a: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        forall|b: int| #![trigger fs[b]] 0 <= b < fs.len() ==> c.servers.contains(fs[b]) && fs[b] != c.my_id,
        0 <= a <= fs.len(),
        0 <= replay(l).commit_index <= replay(l).log.len(),
    ensures
        layer_ok(slog(l, c, fs, a), c),
        replay(slog(l, c, fs, a)) == (LState { sent_len: replay(slog(l, c, fs, a)).sent_len, ..replay(l) }),
        l.is_prefix_of(slog(l, c, fs, a)),
        forall|b: int, j: int| #![trigger fs[b], snap_spec_msg(replay(l), j)] 0 <= b < a && 1 <= j <= replay(l).commit_index ==>
            sent_to(slog(l, c, fs, a), fs[b], snap_spec_msg(replay(l), j)),
    decreases a,
{
    let s0 = replay(l);
    if a <= 0 {
        lemma_prefix_refl(l);
    } else {
        lemma_slog(l, c, fs, a - 1);
        let lp = slog(l, c, fs, a - 1);
        let sp = replay(lp);
        lemma_sflog(lp, c, fs[a - 1], s0.commit_index);
        let la = slog(l, c, fs, a);
        lemma_prefix_trans(l, lp, la);
        assert forall|b: int, j: int| #![trigger fs[b], snap_spec_msg(s0, j)] 0 <= b < a && 1 <= j <= s0.commit_index implies
            sent_to(la, fs[b], snap_spec_msg(s0, j)) by {
            assert(snap_spec_msg(sp, j) == snap_spec_msg(s0, j));
            if b < a - 1 { lemma_sent_to_prefix(lp, la, fs[b], snap_spec_msg(s0, j)); }
        }
    }
}

/// [O4-7] A context a send may carry is one the eager sends go through.
pub proof fn lemma_pctx_index(s: LState, x: int) -> (e: int)
    requires probe_ctx(s, x),
    ensures 0 <= e < pctxs(s).len(), pctxs(s)[e] == x,
{
    if x == 0 { 0 } else {
        lemma_read_ctxs_contains(s.pending_reads, x);
        let j = choose|j: int| 0 <= j < s.pending_reads.len() && (#[trigger] s.pending_reads[j]).ctx == x;
        j + 1
    }
}

/// [O4-7] The contexts the eager sends go through may be carried.
pub proof fn lemma_pctxs_ok(s: LState)
    ensures forall|e: int| #![trigger pctxs(s)[e]] 0 <= e < pctxs(s).len() ==> probe_ctx(s, pctxs(s)[e]),
{
    assert forall|e: int| #![trigger pctxs(s)[e]] 0 <= e < pctxs(s).len() implies probe_ctx(s, pctxs(s)[e]) by {
        if e > 0 {
            lemma_read_ctxs_contains(s.pending_reads, pctxs(s)[e]);
            assert(s.pending_reads[e - 1].ctx == pctxs(s)[e]);
        }
    }
}

/// The two AppendEntries clauses of `sends_ok` at `s` hold in `l2` when every message is sent in `l1`, `l1` a prefix
/// of `l2`, and `t` sends the same messages as `s` with at least its contexts.
pub open spec fn ae_sent(l: Seq<Entry>, c: LConstants, s: LState) -> bool {
    &&& forall|f: int, i: int, h: bool, x: int| #![trigger sent_to(l, f, ae_msg(s, c, i, h, 0, x))]
            c.servers.contains(f) && f != c.my_id && 0 <= i && i + cnt(h) <= s.log.len() && probe_ctx(s, x) ==> sent_to(l, f, ae_msg(s, c, i, h, 0, x))
    &&& forall|f: int, k: int, x: int| #![trigger sent_to(l, f, ae_msg(s, c, 0, false, k, x))]
            c.servers.contains(f) && f != c.my_id && 0 <= k <= s.commit_index && probe_ctx(s, x) ==> sent_to(l, f, ae_msg(s, c, 0, false, k, x))
}

pub proof fn lemma_ae_sent_frame(l1: Seq<Entry>, l2: Seq<Entry>, c: LConstants, s1: LState, s2: LState)
    requires
        ae_sent(l1, c, s1),
        l1.is_prefix_of(l2),
        s2.current_term == s1.current_term,
        s2.commit_index == s1.commit_index,
        s2.log.len() <= s1.log.len(),
        forall|p: int| #![trigger s2.log[p]] 0 <= p < s2.log.len() ==> s2.log[p] == s1.log[p],
        forall|x: int| #[trigger] read_ctxs(s2.pending_reads).contains(x) ==> read_ctxs(s1.pending_reads).contains(x),
    ensures
        ae_sent(l2, c, s2),
{
    assert forall|f: int, i: int, h: bool, x: int| #![trigger sent_to(l2, f, ae_msg(s2, c, i, h, 0, x))]
        c.servers.contains(f) && f != c.my_id && 0 <= i && i + cnt(h) <= s2.log.len() && probe_ctx(s2, x) implies sent_to(l2, f, ae_msg(s2, c, i, h, 0, x)) by {
        if i > 0 { assert(s2.log[i - 1] == s1.log[i - 1]); }
        if h { assert(s2.log[i] == s1.log[i]); }
        assert(ae_msg(s2, c, i, h, 0, x) == ae_msg(s1, c, i, h, 0, x));
        assert(sent_to(l1, f, ae_msg(s1, c, i, h, 0, x)));
        lemma_sent_to_prefix(l1, l2, f, ae_msg(s1, c, i, h, 0, x));
    }
    assert forall|f: int, k: int, x: int| #![trigger sent_to(l2, f, ae_msg(s2, c, 0, false, k, x))]
        c.servers.contains(f) && f != c.my_id && 0 <= k <= s2.commit_index && probe_ctx(s2, x) implies sent_to(l2, f, ae_msg(s2, c, 0, false, k, x)) by {
        assert(ae_msg(s2, c, 0, false, k, x) == ae_msg(s1, c, 0, false, k, x));
        assert(sent_to(l1, f, ae_msg(s1, c, 0, false, k, x)));
        lemma_sent_to_prefix(l1, l2, f, ae_msg(s1, c, 0, false, k, x));
    }
}

/// Sending everything to every follower establishes `sends_ok`.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn lemma_send_all(l: Seq<Entry>, c: LConstants, nsrv: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        c.servers == Set::<int>::range(0, nsrv),
        0 <= c.my_id < nsrv,
        0 <= replay(l).commit_index <= replay(l).log.len(),
        c.conf_eager,   // [O8-3c] a configuration entry carries any committed position (S9 §4e)
    ensures
        layer_ok(all_log(l, c, nsrv), c),
        replay(all_log(l, c, nsrv)) == (LState { sent_len: replay(all_log(l, c, nsrv)).sent_len, ..replay(l) }),
        l.is_prefix_of(all_log(l, c, nsrv)),
        sends_ok(all_log(l, c, nsrv), c),
{
    let fs = followers(c, nsrv);
    let s0 = replay(l);
    let n = s0.log.len() as int;
    let cm = s0.commit_index;
    let xs = pctxs(s0);
    assert forall|b: int| #![trigger fs[b]] 0 <= b < fs.len() implies c.servers.contains(fs[b]) && fs[b] != c.my_id by {}
    lemma_pctxs_ok(s0);
    lemma_xlog(l, c, fs, xs, xs.len() as int);
    let la = xlog(l, c, fs, xs, xs.len() as int);
    let s2 = replay(la);
    assert(s2.pending_reads == s0.pending_reads);
    assert forall|f: int, i: int, h: bool, x: int| #![trigger sent_to(la, f, ae_msg(s2, c, i, h, 0, x))]
        c.servers.contains(f) && f != c.my_id && 0 <= i && i + cnt(h) <= s2.log.len() && probe_ctx(s2, x) implies sent_to(la, f, ae_msg(s2, c, i, h, 0, x)) by {
        let b = if f < c.my_id { f } else { f - 1 };
        assert(fs[b] == f);
        let j = if h { i + n + 1 } else { i };
        assert(fjob(n, cm, j) == (i, h, 0int));
        let e = lemma_pctx_index(s0, x);
        assert(xs[e] == x);
        assert(ae_msg(s2, c, i, h, 0, x) == ae_msg(s0, c, i, h, 0, x));
    }
    assert forall|f: int, k: int, x: int| #![trigger sent_to(la, f, ae_msg(s2, c, 0, false, k, x))]
        c.servers.contains(f) && f != c.my_id && 0 <= k <= s2.commit_index && probe_ctx(s2, x) implies sent_to(la, f, ae_msg(s2, c, 0, false, k, x)) by {
        let b = if f < c.my_id { f } else { f - 1 };
        assert(fs[b] == f);
        let j = 2 * n + 1 + k;
        assert(fjob(n, cm, j) == (0int, false, k));
        let e = lemma_pctx_index(s0, x);
        assert(xs[e] == x);
        assert(ae_msg(s2, c, 0, false, k, x) == ae_msg(s0, c, 0, false, k, x));
    }
    assert(ae_sent(la, c, s2));
    // [O4-4 (d)] then the shares
    lemma_clog(la, c, cm + 1);
    let lc = clog(la, c, cm + 1);
    lemma_prefix_trans(l, la, lc);
    assert(replay(lc) == s2);
    lemma_ae_sent_frame(la, lc, c, s2, s2);
    assert forall|k: int| #![trigger sent_to(lc, 0, ci_msg(s2, k))] 0 <= k <= s2.commit_index implies sent_to(lc, 0, ci_msg(s2, k)) by {
        assert(ci_msg(replay(la), k) == ci_msg(s2, k));
    }
    // [O4-5] then the snapshots
    lemma_slog(lc, c, fs, nsrv - 1);
    let ls = slog(lc, c, fs, nsrv - 1);
    lemma_prefix_trans(l, lc, ls);
    let s3 = replay(ls);
    assert(ls == all_log(l, c, nsrv));
    lemma_ae_sent_frame(lc, ls, c, s2, s3);
    assert forall|k: int| #![trigger sent_to(ls, 0, ci_msg(s3, k))] 0 <= k <= s3.commit_index implies sent_to(ls, 0, ci_msg(s3, k)) by {
        assert(ci_msg(s3, k) == ci_msg(s2, k));
        lemma_sent_to_prefix(lc, ls, 0, ci_msg(s2, k));
    }
    assert forall|f: int, k: int| #![trigger sent_to(ls, f, snap_spec_msg(s3, k))]
        c.servers.contains(f) && f != c.my_id && 1 <= k <= s3.commit_index implies sent_to(ls, f, snap_spec_msg(s3, k)) by {
        let b = if f < c.my_id { f } else { f - 1 };
        assert(fs[b] == f);
        assert(snap_spec_msg(s3, k) == snap_spec_msg(replay(lc), k));
    }
}

/// [O4-4 (d)] The eager sends: every follower's messages (with each probe context), then the shares.
pub open spec fn all_log(l: Seq<Entry>, c: LConstants, nsrv: int) -> Seq<Entry> {
    let la = xlog(l, c, followers(c, nsrv), pctxs(replay(l)), pctxs(replay(l)).len() as int);
    let lc = clog(la, c, replay(l).commit_index + 1);
    slog(lc, c, followers(c, nsrv), nsrv - 1)   // [O4-5] the snapshots
}

// ---------------------------------------------------------------
// [A20-7] The eager sends record no receipt: every segment is opened by a `Tick`
// ---------------------------------------------------------------

pub proof fn lemma_sflog_quiet(l: Seq<Entry>, c: LConstants, f: int, k: int)
    ensures quiet(l, sflog(l, c, f, k)),
    decreases k,
{
    if k <= 0 { lemma_quiet_refl(l); } else {
        lemma_sflog_quiet(l, c, f, k - 1);
        let lp = sflog(l, c, f, k - 1);
        let s = replay(lp);
        lemma_quiet_tick(lp, seq![(LogField::SentLen, LogValue::VInt(sent_after(s, k)))], seq![(f, snap_spec_msg(s, k))], ActionLabel::SendSnapshot { follower: f, snap_index: k });
        lemma_quiet_trans(l, lp, sflog(l, c, f, k));
    }
}

pub proof fn lemma_slog_quiet(l: Seq<Entry>, c: LConstants, fs: Seq<int>, a: int)
    ensures quiet(l, slog(l, c, fs, a)),
    decreases a,
{
    if a <= 0 { lemma_quiet_refl(l); } else {
        lemma_slog_quiet(l, c, fs, a - 1);
        let lp = slog(l, c, fs, a - 1);
        lemma_sflog_quiet(lp, c, fs[a - 1], replay(l).commit_index);
        lemma_quiet_trans(l, lp, slog(l, c, fs, a));
    }
}

pub proof fn lemma_clog_quiet(l: Seq<Entry>, c: LConstants, k: int)
    ensures quiet(l, clog(l, c, k)),
    decreases k,
{
    if k <= 0 { lemma_quiet_refl(l); } else {
        lemma_clog_quiet(l, c, k - 1);
        let lp = clog(l, c, k - 1);
        let s = replay(lp);
        lemma_quiet_tick(lp, Seq::<(LogField, LogValue)>::empty(), seq![(0int, ci_msg(s, k - 1))],
            ActionLabel::ShareCommit { commit: k - 1, commit_term: if k - 1 == 0 { 0 } else { s.log[k - 1 - 1].term } });
        lemma_quiet_trans(l, lp, clog(l, c, k));
    }
}

pub proof fn lemma_flog_quiet(l: Seq<Entry>, c: LConstants, f: int, k: int, x: int)
    ensures quiet(l, flog(l, c, f, k, x)),
    decreases k,
{
    if k <= 0 { lemma_quiet_refl(l); } else {
        lemma_flog_quiet(l, c, f, k - 1, x);
        let lp = flog(l, c, f, k - 1, x);
        let j = fjob(replay(l).log.len() as int, replay(l).commit_index, k - 1);
        let s = replay(lp);
        lemma_quiet_tick(lp, seq![(LogField::SentLen, LogValue::VInt(sent_after(s, j.0 + cnt(j.1))))], seq![(f, ae_msg(s, c, j.0, j.1, j.2, x))], ae_label(s, f, j.0, j.1, j.2, x));
        lemma_quiet_trans(l, lp, flog(l, c, f, k, x));
    }
}

pub proof fn lemma_alog_quiet(l: Seq<Entry>, c: LConstants, fs: Seq<int>, a: int, x: int)
    ensures quiet(l, alog(l, c, fs, a, x)),
    decreases a,
{
    if a <= 0 { lemma_quiet_refl(l); } else {
        lemma_alog_quiet(l, c, fs, a - 1, x);
        let lp = alog(l, c, fs, a - 1, x);
        lemma_flog_quiet(lp, c, fs[a - 1], njobs(replay(l)), x);
        lemma_quiet_trans(l, lp, alog(l, c, fs, a, x));
    }
}

pub proof fn lemma_xlog_quiet(l: Seq<Entry>, c: LConstants, fs: Seq<int>, xs: Seq<int>, d: int)
    ensures quiet(l, xlog(l, c, fs, xs, d)),
    decreases d,
{
    if d <= 0 { lemma_quiet_refl(l); } else {
        lemma_xlog_quiet(l, c, fs, xs, d - 1);
        let lp = xlog(l, c, fs, xs, d - 1);
        lemma_alog_quiet(lp, c, fs, fs.len() as int, xs[d - 1]);
        lemma_quiet_trans(l, lp, xlog(l, c, fs, xs, d));
    }
}

/// [A20-7] The eager sends of one step record no receipt.
pub proof fn lemma_all_log_quiet(l: Seq<Entry>, c: LConstants, nsrv: int)
    ensures quiet(l, all_log(l, c, nsrv)),
{
    let la = xlog(l, c, followers(c, nsrv), pctxs(replay(l)), pctxs(replay(l)).len() as int);
    let lc = clog(la, c, replay(l).commit_index + 1);
    lemma_xlog_quiet(l, c, followers(c, nsrv), pctxs(replay(l)), pctxs(replay(l)).len() as int);
    lemma_clog_quiet(la, c, replay(l).commit_index + 1);
    lemma_slog_quiet(lc, c, followers(c, nsrv), nsrv - 1);
    lemma_quiet_trans(l, la, lc);
    lemma_quiet_trans(l, lc, all_log(l, c, nsrv));
}

/// A step that keeps the leader's term, log and commit, and adds no read context (or ends its leadership), keeps
/// `sends_ok`.
pub proof fn lemma_sends_frame(l1: Seq<Entry>, l2: Seq<Entry>, c: LConstants)
    requires
        sends_ok(l1, c),
        l1.is_prefix_of(l2),
        replay(l2).role is Leader ==> replay(l1).role is Leader && same_msgs(replay(l1), replay(l2)),
    ensures
        sends_ok(l2, c),
{
    let s1 = replay(l1);
    let s2 = replay(l2);
    if s2.role is Leader {
        assert(ae_sent(l1, c, s1));
        lemma_ae_sent_frame(l1, l2, c, s1, s2);
        assert forall|k: int| #![trigger sent_to(l2, 0, ci_msg(s2, k))] 0 <= k <= s2.commit_index implies sent_to(l2, 0, ci_msg(s2, k)) by {
            assert(ci_msg(s2, k) == ci_msg(s1, k));
            assert(sent_to(l1, 0, ci_msg(s1, k)));
            lemma_sent_to_prefix(l1, l2, 0, ci_msg(s1, k));
        }
        assert forall|f: int, k: int| #![trigger sent_to(l2, f, snap_spec_msg(s2, k))]
            c.servers.contains(f) && f != c.my_id && 1 <= k <= s2.commit_index implies sent_to(l2, f, snap_spec_msg(s2, k)) by {
            assert(snap_spec_msg(s2, k) == snap_spec_msg(s1, k));
            assert(sent_to(l1, f, snap_spec_msg(s1, k)));
            lemma_sent_to_prefix(l1, l2, f, snap_spec_msg(s1, k));
        }
    }
}

/// [O4-6] The sends stay recorded when the log shrinks to a prefix holding the commit (a restart as leader: the
/// durable prefix, the commit within it) and no read context is added.
pub proof fn lemma_sends_prefix(l1: Seq<Entry>, l2: Seq<Entry>, c: LConstants)
    requires
        sends_ok(l1, c),
        l1.is_prefix_of(l2),
        replay(l2).role is Leader ==> replay(l1).role is Leader
            && replay(l2).current_term == replay(l1).current_term
            && replay(l2).commit_index == replay(l1).commit_index
            && replay(l2).log.is_prefix_of(replay(l1).log)
            && replay(l2).commit_index <= replay(l2).log.len()
            && replay(l2).pending_reads == replay(l1).pending_reads,   // [O4-7]
    ensures
        sends_ok(l2, c),
{
    let s1 = replay(l1);
    let s2 = replay(l2);
    if s2.role is Leader {
        assert(ae_sent(l1, c, s1));
        assert forall|p: int| #![trigger s2.log[p]] 0 <= p < s2.log.len() implies s2.log[p] == s1.log[p] by {}
        lemma_ae_sent_frame(l1, l2, c, s1, s2);
        assert forall|k: int| #![trigger sent_to(l2, 0, ci_msg(s2, k))] 0 <= k <= s2.commit_index implies sent_to(l2, 0, ci_msg(s2, k)) by {
            if k > 0 { assert(s2.log[k - 1] == s1.log[k - 1]); }
            assert(ci_msg(s2, k) == ci_msg(s1, k));
            assert(sent_to(l1, 0, ci_msg(s1, k)));
            lemma_sent_to_prefix(l1, l2, 0, ci_msg(s1, k));
        }
        assert forall|f: int, k: int| #![trigger sent_to(l2, f, snap_spec_msg(s2, k))]
            c.servers.contains(f) && f != c.my_id && 1 <= k <= s2.commit_index implies sent_to(l2, f, snap_spec_msg(s2, k)) by {
            assert(s2.log[k - 1] == s1.log[k - 1]);
            assert(s2.log.take(k) =~= s1.log.take(k));
            assert(snap_spec_msg(s2, k) == snap_spec_msg(s1, k));
            assert(sent_to(l1, f, snap_spec_msg(s1, k)));
            lemma_sent_to_prefix(l1, l2, f, snap_spec_msg(s1, k));
        }
    }
}

impl RaftState {
    /// [O4-3] The leader's eager sends (coupling.md §2.7): every message a stream could build from the current state,
    /// to every follower. The sent prefix grows; nothing else in the view changes.
    pub fn ghost_send_all(&mut self)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            replay(old(self).glog()).role is Leader,
            old(self).gc().servers == Set::<int>::range(0, old(self).gs.universe@.len() as int),
            0 <= old(self).gc().my_id < old(self).gs.universe@.len(),
            0 <= replay(old(self).glog()).commit_index <= replay(old(self).glog()).log.len(),
            old(self).gc().conf_eager,   // [O8-3c] a configuration entry carries any committed position (S9 §4e)
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self), // [O11] the log only grows
            self.log_ok(),
            fully_closed(self.glog()),
            old(self).glog().is_prefix_of(self.glog()),
            replay(self.glog()) == (LState { sent_len: self.gs.sent_g@, ..replay(old(self).glog()) }),
            sends_ok(self.glog(), self.gc()),
            RaftState::raw_grows(old(self), self), RaftState::bounds_kept(old(self), self),   // [O10-13]
            *self == (RaftState { gs: GhostState { tl: self.gs.tl, sent_g: self.gs.sent_g, ..old(self).gs }, ..*old(self) }),
    {
        let ghost l = self.glog();
        let ghost c = self.gs.c@;
        let ghost nsrv = self.gs.universe@.len() as int;
        proof { lemma_send_all(l, c, nsrv); lemma_all_log_quiet(l, c, nsrv); }   // [A20-7] no receipt
        let ghost l2 = all_log(l, c, nsrv);
        self.ghost_extend(Ghost(l2), Ghost(None));   // [O10-13] the streams send at the step: the sends are recorded now
        proof { reveal(RaftState::tick_post); }
        self.gs.sent_g = Ghost(replay(l2).sent_len);
    }
}

} // verus!
