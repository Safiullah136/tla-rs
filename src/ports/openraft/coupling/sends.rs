//! [O4-3] The replication streams' messages, recorded eagerly (coupling.md §2.7): while the node leads, after every
//! step that changes its log or its commit index, the ghost log records every AppendEntries a stream or a heartbeat
//! worker could build from the current state, one closed `LSendAppendEntries` segment each.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{LSendAppendEntries, sent_after};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed, log_inv, routed};
use crate::protocol::RaftOR::ghost_log::wf as log_wf;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::raft_state::RaftState;

verus! {

/// The message a stream builds at `prev = i`: a heartbeat (no entry), or the entry at `i + 1`; the term, the leader
/// and the commit are the leader's.
pub open spec fn ae_msg(s: LState, c: LConstants, i: int, has_entry: bool) -> LRaftMessage {
    LRaftMessage::AppendEntries {
        term: s.current_term,
        leader: c.my_id,
        prev_index: i,
        prev_term: if i > 0 { s.log[i - 1].term } else { 0 },
        entry_term: if has_entry { s.log[i].term } else { 0 },
        value: if has_entry { s.log[i].value } else { 0 },
        entry_change: if has_entry { s.log[i].change } else { LConfChange::NoChange },
        has_entry: has_entry,
        leader_commit: s.commit_index,
        read_ctx: 0,
    }
}

/// The label of that send.
pub open spec fn ae_label(s: LState, f: int, i: int, has_entry: bool) -> ActionLabel {
    ActionLabel::SendAppendEntries {
        follower: f,
        entry_term: if has_entry { s.log[i].term } else { 0 },
        entry_value: if has_entry { s.log[i].value } else { 0 },
        entry_change: if has_entry { s.log[i].change } else { LConfChange::NoChange },
        prev_log_index: i,
        prev_log_term: if i > 0 { s.log[i - 1].term } else { 0 },
        has_entry: has_entry,
        leader_commit: s.commit_index,
        read_ctx: 0,
    }
}

pub open spec fn cnt(h: bool) -> int { if h { 1 } else { 0 } }

/// `m` was sent to `d`.
pub open spec fn sent_to(log: Seq<Entry>, d: int, m: LRaftMessage) -> bool {
    exists|k: int| #![trigger log[k]] 0 <= k < log.len() && log[k] == Entry::Send(d, m)
}

/// The fields of the state a stream's message depends on.
pub open spec fn same_msgs(s: LState, t: LState) -> bool {
    &&& s.current_term == t.current_term
    &&& s.log == t.log
    &&& s.commit_index == t.commit_index
}

/// E1 for the streams: while leading, every message a stream could build from the current state was sent.
pub open spec fn sends_ok(log: Seq<Entry>, c: LConstants) -> bool {
    let s = replay(log);
    s.role is Leader ==> forall|f: int, i: int, h: bool| #![trigger sent_to(log, f, ae_msg(s, c, i, h))]
        c.servers.contains(f) && f != c.my_id && 0 <= i && i + cnt(h) <= s.log.len() ==> sent_to(log, f, ae_msg(s, c, i, h))
}

/// The `k`-th of follower `f`'s `2n + 1` messages: the heartbeats at `0..=n`, then the entries at `0..n`.
pub open spec fn fjob(n: int, k: int) -> (int, bool) {
    if k <= n { (k, false) } else { (k - n - 1, true) }
}

/// One send.
pub open spec fn send_seg(l: Seq<Entry>, c: LConstants, f: int, i: int, h: bool) -> Seq<Entry> {
    let s = replay(l);
    segment(l, Entry::Tick, seq![(LogField::SentLen, LogValue::VInt(sent_after(s, i + cnt(h))))], seq![(f, ae_msg(s, c, i, h))], ae_label(s, f, i, h))
}

/// The first `k` of follower `f`'s messages.
pub open spec fn flog(l: Seq<Entry>, c: LConstants, f: int, k: int) -> Seq<Entry>
    decreases k,
{
    if k <= 0 { l } else {
        let lp = flog(l, c, f, k - 1);
        let j = fjob(replay(l).log.len() as int, k - 1);
        send_seg(lp, c, f, j.0, j.1)
    }
}

/// The followers: every server but this one (the servers are `0..N`).
pub open spec fn followers(c: LConstants, nsrv: int) -> Seq<int> {
    Seq::new((nsrv - 1) as nat, |a: int| if a < c.my_id { a } else { a + 1 })
}

/// All messages of the first `a` followers.
pub open spec fn alog(l: Seq<Entry>, c: LConstants, fs: Seq<int>, a: int) -> Seq<Entry>
    decreases a,
{
    if a <= 0 { l } else {
        let lp = alog(l, c, fs, a - 1);
        flog(lp, c, fs[a - 1], 2 * replay(l).log.len() as int + 1)
    }
}

/// The log layer's invariants, together.
pub open spec fn layer_ok(l: Seq<Entry>, c: LConstants) -> bool {
    &&& log_inv(l, c)
    &&& log_wf(l)
    &&& routed(l)
    &&& fully_closed(l)
}

pub proof fn lemma_sent_to_prefix(l1: Seq<Entry>, l2: Seq<Entry>, d: int, m: LRaftMessage)
    requires sent_to(l1, d, m), l1.is_prefix_of(l2),
    ensures sent_to(l2, d, m),
{
    let k = choose|k: int| #![trigger l1[k]] 0 <= k < l1.len() && l1[k] == Entry::Send(d, m);
    assert(l2[k] == l1[k]);
}

/// One send keeps the layer's invariants, changes the replay's sent prefix only, and records its message to `f`.
pub proof fn lemma_send_seg(l: Seq<Entry>, c: LConstants, f: int, i: int, h: bool)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        c.servers.contains(f), f != c.my_id,
        0 <= i, i + cnt(h) <= replay(l).log.len(),
        0 <= replay(l).commit_index,
    ensures
        layer_ok(send_seg(l, c, f, i, h), c),
        replay(send_seg(l, c, f, i, h)) == (LState { sent_len: sent_after(replay(l), i + cnt(h)), ..replay(l) }),
        l.is_prefix_of(send_seg(l, c, f, i, h)),
        sent_to(send_seg(l, c, f, i, h), f, ae_msg(replay(l), c, i, h)),
{
    let s = replay(l);
    let sets = seq![(LogField::SentLen, LogValue::VInt(sent_after(s, i + cnt(h))))];
    let sends = seq![(f, ae_msg(s, c, i, h))];
    let label = ae_label(s, f, i, h);
    assert(sets.drop_last() =~= Seq::<(LogField, LogValue)>::empty());
    assert(sends.drop_last() =~= Seq::<(int, LRaftMessage)>::empty());
    lemma_apply_sets_empty(s);
    assert(apply_sets(s, sets) == (LState { sent_len: sent_after(s, i + cnt(h)), ..s }));
    assert(send_msgs(sends) =~= seq![ae_msg(s, c, i, h)]);
    assert(LSendAppendEntries(s, apply_sets(s, sets), c, f,
        if h { s.log[i].term } else { 0 }, if h { s.log[i].value } else { 0 }, if h { s.log[i].change } else { LConfChange::NoChange },
        i, if i > 0 { s.log[i - 1].term } else { 0 }, h, s.commit_index, 0, send_msgs(sends)));
    assert(segment_ok(s, c, Entry::Tick, sets, sends, label));
    lemma_segment(l, Entry::Tick, sets, sends, label, c);
    let l2 = send_seg(l, c, f, i, h);
    let l1 = push_sets(l.push(Entry::Tick), sets);
    assert(push_sets(l.push(Entry::Tick), Seq::<(LogField, LogValue)>::empty()) == l.push(Entry::Tick));
    assert(push_sends(l1, Seq::<(int, LRaftMessage)>::empty()) == l1);
    assert(l2[l.len() as int + 2] == Entry::Send(f, ae_msg(s, c, i, h)));
}

/// Follower `f`'s first `k` messages.
pub proof fn lemma_flog(l: Seq<Entry>, c: LConstants, f: int, k: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        c.servers.contains(f), f != c.my_id,
        0 <= k <= 2 * replay(l).log.len() + 1,
        0 <= replay(l).commit_index,
    ensures
        layer_ok(flog(l, c, f, k), c),
        replay(flog(l, c, f, k)) == (LState { sent_len: replay(flog(l, c, f, k)).sent_len, ..replay(l) }),
        replay(l).sent_len <= replay(flog(l, c, f, k)).sent_len,
        replay(flog(l, c, f, k)).sent_len <= replay(l).sent_len || replay(flog(l, c, f, k)).sent_len <= replay(l).log.len(),
        k > replay(l).log.len() ==> replay(flog(l, c, f, k)).sent_len >= replay(l).log.len(),
        l.is_prefix_of(flog(l, c, f, k)),
        forall|j: int| #![trigger fjob(replay(l).log.len() as int, j)] 0 <= j < k ==>
            sent_to(flog(l, c, f, k), f, ae_msg(replay(l), c, fjob(replay(l).log.len() as int, j).0, fjob(replay(l).log.len() as int, j).1)),
    decreases k,
{
    let s0 = replay(l);
    let n = s0.log.len() as int;
    if k <= 0 {
        lemma_prefix_refl(l);
    } else {
        lemma_flog(l, c, f, k - 1);
        let lp = flog(l, c, f, k - 1);
        let sp = replay(lp);
        let j = fjob(n, k - 1);
        assert(ae_msg(sp, c, j.0, j.1) == ae_msg(s0, c, j.0, j.1));
        lemma_send_seg(lp, c, f, j.0, j.1);
        let lk = flog(l, c, f, k);
        assert(lk == send_seg(lp, c, f, j.0, j.1));
        lemma_prefix_trans(l, lp, lk);
        assert forall|jj: int| #![trigger fjob(n, jj)] 0 <= jj < k implies
            sent_to(lk, f, ae_msg(s0, c, fjob(n, jj).0, fjob(n, jj).1)) by {
            if jj < k - 1 {
                lemma_sent_to_prefix(lp, lk, f, ae_msg(s0, c, fjob(n, jj).0, fjob(n, jj).1));
            }
        }
    }
}

/// The first `a` followers' messages.
pub proof fn lemma_alog(l: Seq<Entry>, c: LConstants, fs: Seq<int>, a: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        forall|b: int| #![trigger fs[b]] 0 <= b < fs.len() ==> c.servers.contains(fs[b]) && fs[b] != c.my_id,
        0 <= a <= fs.len(),
        0 <= replay(l).commit_index,
    ensures
        layer_ok(alog(l, c, fs, a), c),
        replay(alog(l, c, fs, a)) == (LState { sent_len: replay(alog(l, c, fs, a)).sent_len, ..replay(l) }),
        replay(l).sent_len <= replay(alog(l, c, fs, a)).sent_len,
        replay(alog(l, c, fs, a)).sent_len <= replay(l).sent_len || replay(alog(l, c, fs, a)).sent_len <= replay(l).log.len(),
        a > 0 ==> replay(alog(l, c, fs, a)).sent_len >= replay(l).log.len(),
        l.is_prefix_of(alog(l, c, fs, a)),
        forall|b: int, j: int| #![trigger fs[b], fjob(replay(l).log.len() as int, j)] 0 <= b < a && 0 <= j < 2 * replay(l).log.len() + 1 ==>
            sent_to(alog(l, c, fs, a), fs[b], ae_msg(replay(l), c, fjob(replay(l).log.len() as int, j).0, fjob(replay(l).log.len() as int, j).1)),
    decreases a,
{
    let s0 = replay(l);
    let n = s0.log.len() as int;
    if a <= 0 {
        lemma_prefix_refl(l);
    } else {
        lemma_alog(l, c, fs, a - 1);
        let lp = alog(l, c, fs, a - 1);
        let sp = replay(lp);
        assert(sp.log.len() == n);
        lemma_flog(lp, c, fs[a - 1], 2 * n + 1);
        let la = alog(l, c, fs, a);
        assert(la == flog(lp, c, fs[a - 1], 2 * n + 1));
        lemma_prefix_trans(l, lp, la);
        assert forall|b: int, j: int| #![trigger fs[b], fjob(n, j)] 0 <= b < a && 0 <= j < 2 * n + 1 implies
            sent_to(la, fs[b], ae_msg(s0, c, fjob(n, j).0, fjob(n, j).1)) by {
            assert(ae_msg(sp, c, fjob(n, j).0, fjob(n, j).1) == ae_msg(s0, c, fjob(n, j).0, fjob(n, j).1));
            if b < a - 1 {
                lemma_sent_to_prefix(lp, la, fs[b], ae_msg(s0, c, fjob(n, j).0, fjob(n, j).1));
            }
        }
    }
}

/// Sending everything to every follower establishes `sends_ok`.
pub proof fn lemma_send_all(l: Seq<Entry>, c: LConstants, nsrv: int)
    requires
        layer_ok(l, c),
        replay(l).role is Leader,
        c.servers == Set::<int>::range(0, nsrv),
        0 <= c.my_id < nsrv,
        0 <= replay(l).commit_index,
    ensures
        layer_ok(alog(l, c, followers(c, nsrv), nsrv - 1), c),
        replay(alog(l, c, followers(c, nsrv), nsrv - 1)) == (LState { sent_len: replay(alog(l, c, followers(c, nsrv), nsrv - 1)).sent_len, ..replay(l) }),
        l.is_prefix_of(alog(l, c, followers(c, nsrv), nsrv - 1)),
        sends_ok(alog(l, c, followers(c, nsrv), nsrv - 1), c),
{
    let fs = followers(c, nsrv);
    let s0 = replay(l);
    let n = s0.log.len() as int;
    assert forall|b: int| #![trigger fs[b]] 0 <= b < fs.len() implies c.servers.contains(fs[b]) && fs[b] != c.my_id by {}
    lemma_alog(l, c, fs, nsrv - 1);
    let la = alog(l, c, fs, nsrv - 1);
    let s2 = replay(la);
    assert forall|f: int, i: int, h: bool| #![trigger sent_to(la, f, ae_msg(s2, c, i, h))]
        c.servers.contains(f) && f != c.my_id && 0 <= i && i + cnt(h) <= s2.log.len() implies sent_to(la, f, ae_msg(s2, c, i, h)) by {
        let b = if f < c.my_id { f } else { f - 1 };
        assert(fs[b] == f);
        let j = if h { i + n + 1 } else { i };
        assert(fjob(n, j) == (i, h));
        assert(ae_msg(s2, c, i, h) == ae_msg(s0, c, i, h));
    }
}

/// A step that keeps the leader's term, log and commit (or ends its leadership) keeps `sends_ok`.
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
        assert forall|f: int, i: int, h: bool| #![trigger sent_to(l2, f, ae_msg(s2, c, i, h))]
            c.servers.contains(f) && f != c.my_id && 0 <= i && i + cnt(h) <= s2.log.len() implies sent_to(l2, f, ae_msg(s2, c, i, h)) by {
            assert(ae_msg(s2, c, i, h) == ae_msg(s1, c, i, h));
            assert(sent_to(l1, f, ae_msg(s1, c, i, h)));
            lemma_sent_to_prefix(l1, l2, f, ae_msg(s1, c, i, h));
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
            0 <= replay(old(self).glog()).commit_index,
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            old(self).glog().is_prefix_of(self.glog()),
            replay(self.glog()) == (LState { sent_len: self.gs.sent_g@, ..replay(old(self).glog()) }),
            sends_ok(self.glog(), self.gc()),
            *self == (RaftState { gs: GhostState { log: self.gs.log, sent_g: self.gs.sent_g, ..old(self).gs }, ..*old(self) }),
    {
        let ghost l = self.gs.log@;
        let ghost c = self.gs.c@;
        let ghost nsrv = self.gs.universe@.len() as int;
        proof { lemma_send_all(l, c, nsrv); }
        let ghost l2 = alog(l, c, followers(c, nsrv), nsrv - 1);
        self.gs.log = Ghost(l2);
        self.gs.sent_g = Ghost(replay(l2).sent_len);
    }
}

} // verus!
