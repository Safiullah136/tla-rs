//! [B45, M5-4] The run of crashing raft-rs nodes, folded by hand (docs/ghost-log/raftrs/b45.md §3d).
//! Verification only: declared from `ports/mod.rs` like the compose bridge.
//!
//! A node's history is its incarnations' certified logs and the cuts of the crashed ones (`Hist`). Its events are
//! the segments each incarnation ran before its cut and, for a crashed one, the restart (`evs`). This part: the
//! events and where an event sits.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, init_state};
use crate::protocol::Raft::crash::{pre_at, commit_quorum_plus, lemma_leader_commit_label, lemma_quorum_plus_mono};
use crate::protocol::Raft::ghost_log::{seg_state, ActionLabel, action_holds};
use crate::protocol::Raft::ghost_log_compose as rc;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::Raft::refinement_proof::step_kinds as SK;
use crate::protocol::RaftOR::subsumption::plus::{PlusState, PlusStep, plus_step_ok, act_ok, durable_after, durable_inv, plus_guard,
    restart_ok};
use crate::protocol::RaftOR::subsumption::plus_embed::lemma_kind_log_kept;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as core;
use crate::ports::raftrs::certs::{durable_pos, mark_hs, restart_log, cert_at, certs_ok_of, commits_ok, no_self_sends,
    self_send, is_commit_close, commit_close_index, commit_witnessed, persisted_ok_log};
use crate::ports::raftrs_crash_run::{cut_ok, restarted, lemma_closed_pos, lemma_kpos_mono, lemma_cert_at_closed,
    lemma_restart_log_replay, lemma_restart_step};
use crate::protocol::Raft::crash::{LRestartRS, restart_global_ok, terms_bounded, campaigning};
use crate::protocol::RaftOR::subsumption::plus::plus_init;

verus! {

/// A node's history: its incarnations' logs, and for each crashed one (all but the last) its cut.
pub struct Hist {
    pub incs: Seq<Seq<GEntry>>,
    pub cuts: Seq<int>,
}

/// A node's event: segment `k` of incarnation `j`, or incarnation `j`'s restart.
pub enum Ev {
    Seg { j: int, k: int },
    Restart { j: int },
}

pub open spec fn crashed(h: Hist, j: int) -> bool { j + 1 < h.incs.len() }

/// Incarnation `j`'s persisted certificate at its crash.
pub open spec fn p_of(h: Hist, j: int) -> int { durable_pos(h.incs[j]) }

/// The log incarnation `j + 1` starts with.
pub open spec fn rl_of(h: Hist, j: int) -> Seq<GEntry> {
    restart_log(h.incs[j].take(p_of(h, j)), mark_hs(h.incs[j][p_of(h, j)]))
}

/// Incarnation `j`'s first own segment (after its restart prefix).
pub open spec fn own_lo(h: Hist, j: int) -> int {
    if j <= 0 { 0 } else { gc::nsegs::<RaftP>(rl_of(h, j - 1)) }
}

/// The end of incarnation `j`'s run: the segments before its cut, or all of them.
pub open spec fn own_hi(h: Hist, j: int) -> int {
    if crashed(h, j) { gc::nsegs::<RaftP>(h.incs[j].take(h.cuts[j])) } else { gc::nsegs::<RaftP>(h.incs[j]) }
}

pub open spec fn nown(h: Hist, j: int) -> int {
    if own_hi(h, j) >= own_lo(h, j) { own_hi(h, j) - own_lo(h, j) } else { 0 }
}

/// Incarnation `j`'s events.
pub open spec fn inc_evs(h: Hist, j: int) -> Seq<Ev> {
    Seq::new(nown(h, j) as nat, |t: int| Ev::Seg { j, k: own_lo(h, j) + t })
        + if crashed(h, j) { seq![Ev::Restart { j }] } else { Seq::<Ev>::empty() }
}

/// The events of incarnations `0 .. j`.
pub open spec fn evs_upto(h: Hist, j: int) -> Seq<Ev>
    decreases j,
{
    if j <= 0 { Seq::<Ev>::empty() } else { evs_upto(h, j - 1) + inc_evs(h, j - 1) }
}

pub open spec fn evs(h: Hist) -> Seq<Ev> { evs_upto(h, h.incs.len() as int) }

pub open spec fn nevs_upto(h: Hist, j: int) -> int { evs_upto(h, j).len() as int }

/// The events of the first incarnations are a prefix of those of more.
pub proof fn lemma_evs_prefix(h: Hist, j1: int, j2: int)
    requires 0 <= j1 <= j2,
    ensures
        evs_upto(h, j1).len() <= evs_upto(h, j2).len(),
        forall|e: int| 0 <= e < evs_upto(h, j1).len() ==> #[trigger] evs_upto(h, j2)[e] == evs_upto(h, j1)[e],
    decreases j2 - j1,
{
    if j1 < j2 {
        lemma_evs_prefix(h, j1, j2 - 1);
        let a = evs_upto(h, j2 - 1);
        assert(evs_upto(h, j2) == a + inc_evs(h, j2 - 1));
        assert forall|e: int| 0 <= e < evs_upto(h, j1).len() implies #[trigger] evs_upto(h, j2)[e] == evs_upto(h, j1)[e] by {
            assert(evs_upto(h, j2)[e] == a[e]);
        }
    }
}

/// The event at offset `t` of incarnation `j`'s events.
pub proof fn lemma_evs_at(h: Hist, j: int, t: int)
    requires 0 <= j < h.incs.len(), 0 <= t < inc_evs(h, j).len(),
    ensures
        nevs_upto(h, j) + t < evs(h).len(),
        evs(h)[nevs_upto(h, j) + t] == inc_evs(h, j)[t],
{
    lemma_evs_prefix(h, j + 1, h.incs.len() as int);
    assert(evs_upto(h, j + 1) == evs_upto(h, j) + inc_evs(h, j));
    assert(evs_upto(h, j + 1)[nevs_upto(h, j) + t] == inc_evs(h, j)[t]);
}

/// Every event sits in one incarnation, at one offset.
pub proof fn lemma_evs_where(h: Hist, e: int) -> (jt: (int, int))
    requires 0 <= e < evs(h).len(),
    ensures
        0 <= jt.0 < h.incs.len(), 0 <= jt.1 < inc_evs(h, jt.0).len(),
        e == nevs_upto(h, jt.0) + jt.1,
{
    lemma_evs_where_upto(h, h.incs.len() as int, e)
}

proof fn lemma_evs_where_upto(h: Hist, j: int, e: int) -> (jt: (int, int))
    requires 0 <= j, 0 <= e < evs_upto(h, j).len(),
    ensures
        0 <= jt.0 < j, 0 <= jt.1 < inc_evs(h, jt.0).len(),
        e == nevs_upto(h, jt.0) + jt.1,
    decreases j,
{
    assert(j > 0);
    assert(evs_upto(h, j) == evs_upto(h, j - 1) + inc_evs(h, j - 1));
    if e < evs_upto(h, j - 1).len() {
        lemma_evs_where_upto(h, j - 1, e)
    } else {
        (j - 1, e - nevs_upto(h, j - 1))
    }
}

/// The incarnation and segment index of the state a node is in before its event `e`: the segment's, the cut's for
/// a restart, the last incarnation's end after its last event.
pub open spec fn pos_of(h: Hist, e: int) -> (int, int) {
    if 0 <= e < evs(h).len() {
        match evs(h)[e] {
            Ev::Seg { j, k } => (j, k),
            Ev::Restart { j } => (j, own_hi(h, j)),
        }
    } else {
        (h.incs.len() - 1, own_hi(h, h.incs.len() - 1))
    }
}

/// The state a node is in before its event `e`.
pub open spec fn state_before(h: Hist, e: int) -> LState {
    pre_at(h.incs[pos_of(h, e).0], pos_of(h, e).1)
}

// ---------------------------------------------------------------
// A valid history
// ---------------------------------------------------------------

/// An incarnation's log is a certificate of the port: certified, its Readies certified, its commits witnessed, no
/// append or snapshot sent to itself.
pub open spec fn inc_ok(l: Seq<GEntry>, c: LConstants, u: Set<u64>) -> bool {
    &&& gc::node_cert_from::<RaftP>(init_state(), l, c)
    &&& certs_ok_of(c, u, l)
    &&& commits_ok(l, c)
    &&& no_self_sends(l, c.my_id)
}

/// Incarnation `j` crashed at its cut, after persisting something of its own (one that persisted nothing of its own
/// emitted nothing and is left out: the next starts from the same log), and the next starts from its persisted
/// certificate.
pub open spec fn crash_ok(h: Hist, j: int) -> bool {
    &&& cut_ok(h.incs[j], h.cuts[j])
    &&& (j >= 1 ==> p_of(h, j) >= rl_of(h, j - 1).len())
    &&& h.incs[j + 1].len() >= rl_of(h, j).len()
    &&& h.incs[j + 1].take(rl_of(h, j).len() as int) == rl_of(h, j)
}

pub open spec fn hist_ok(h: Hist, c: LConstants, u: Set<u64>) -> bool {
    &&& h.incs.len() >= 1
    &&& h.cuts.len() + 1 == h.incs.len()
    &&& forall|j: int| 0 <= j < h.incs.len() ==> inc_ok(#[trigger] h.incs[j], c, u)
    &&& forall|j: int| 0 <= j < h.cuts.len() ==> #[trigger] crash_ok(h, j)
}

/// The state at the start of incarnation `j + 1`'s own part: the restarted persisted certificate of `j`.
pub proof fn lemma_restart_prefix_state(h: Hist, c: LConstants, u: Set<u64>, j: int)
    requires hist_ok(h, c, u), 0 <= j < h.cuts.len(),
    ensures
        h.incs[j + 1].len() >= rl_of(h, j).len(),
        h.incs[j + 1].take(rl_of(h, j).len() as int) == rl_of(h, j),
        core::fully_closed::<RaftP>(h.incs[j + 1].take(rl_of(h, j).len() as int)),
        own_lo(h, j + 1) == gc::nsegs::<RaftP>(h.incs[j + 1].take(rl_of(h, j).len() as int)),
        own_lo(h, j + 1) <= gc::nsegs::<RaftP>(h.incs[j + 1]),
        pre_at(h.incs[j + 1], own_lo(h, j + 1)) == restarted(cert_at(h.incs[j], p_of(h, j)).view),
{
    assert(crash_ok(h, j));
    let l = h.incs[j];
    let p = p_of(h, j);
    let rl = rl_of(h, j);
    let l1 = h.incs[j + 1];
    assert(l1.take(rl.len() as int) == rl);
    assert(core::fully_closed::<RaftP>(rl)) by {
        assert(core::is_close(rl.last()));
    }
    lemma_closed_pos(l1, rl.len() as int);
    lemma_restart_log_replay(l.take(p), mark_hs(l[p]));
}

/// Incarnation `j`'s own segments lie within its log, and a crashed one's end is its cut's state.
pub proof fn lemma_own_bounds(h: Hist, c: LConstants, u: Set<u64>, j: int)
    requires hist_ok(h, c, u), 0 <= j < h.incs.len(),
    ensures
        0 <= own_lo(h, j) <= own_hi(h, j) <= gc::nsegs::<RaftP>(h.incs[j]),
        nown(h, j) == own_hi(h, j) - own_lo(h, j),
        crashed(h, j) ==> pre_at(h.incs[j], own_hi(h, j)) == replay(h.incs[j].take(h.cuts[j])),
{
    let l = h.incs[j];
    assert(inc_ok(l, c, u));
    assert(l.take(l.len() as int) =~= l);
    core::lemma_boundaries_basic::<RaftP>(l);
    if j >= 1 {
        lemma_restart_prefix_state(h, c, u, j - 1);
    }
    if crashed(h, j) {
        assert(crash_ok(h, j));
        let x = h.cuts[j];
        lemma_cert_at_closed(c, u, l, x);
        lemma_closed_pos(l, x);
        if j >= 1 {
            lemma_kpos_mono(l, rl_of(h, j - 1).len() as int, x);
        }
    } else if j >= 1 {
        lemma_kpos_mono(l, rl_of(h, j - 1).len() as int, l.len() as int);
    }
}

/// The state after event `e`.
pub open spec fn state_after(h: Hist, e: int) -> LState {
    match evs(h)[e] {
        Ev::Seg { j, k } => pre_at(h.incs[j], k + 1),
        Ev::Restart { j } => restarted(cert_at(h.incs[j], p_of(h, j)).view),
    }
}

/// The state after an event is the state before the next.
pub proof fn lemma_next_state(h: Hist, c: LConstants, u: Set<u64>, e: int)
    requires hist_ok(h, c, u), 0 <= e < evs(h).len(),
    ensures
        state_after(h, e) == state_before(h, e + 1),
        evs(h)[e] matches Ev::Seg { j, k } ==> pos_of(h, e + 1) == (j, k + 1) && 0 <= j < h.incs.len()
            && own_lo(h, j) <= k < own_hi(h, j),
        evs(h)[e] matches Ev::Restart { j } ==> pos_of(h, e + 1) == (j + 1, own_lo(h, j + 1)) && 0 <= j < h.cuts.len(),
{
    let (j, t) = lemma_evs_where(h, e);
    lemma_evs_at(h, j, t);
    lemma_own_bounds(h, c, u, j);
    let m = h.incs.len() as int;
    if t < nown(h, j) {
        assert(evs(h)[e] == Ev::Seg { j, k: own_lo(h, j) + t });
        if t + 1 < nown(h, j) {
            lemma_evs_at(h, j, t + 1);
        } else if crashed(h, j) {
            lemma_evs_at(h, j, t + 1);
            assert(inc_evs(h, j)[t + 1] == Ev::Restart { j });
        } else {
            assert(j == m - 1);
            assert(nevs_upto(h, j + 1) == e + 1);
            assert(evs(h).len() == e + 1);
        }
    } else {
        assert(crashed(h, j) && t == nown(h, j));
        assert(evs(h)[e] == Ev::Restart { j });
        lemma_restart_prefix_state(h, c, u, j);
        lemma_own_bounds(h, c, u, j + 1);
        assert(nevs_upto(h, j + 1) == e + 1);
        if nown(h, j + 1) > 0 || crashed(h, j + 1) {
            lemma_evs_at(h, j + 1, 0);
            if nown(h, j + 1) == 0 {
                assert(inc_evs(h, j + 1)[0] == Ev::Restart { j: j + 1 });
            }
        } else {
            assert(j + 1 == m - 1);
            assert(evs(h).len() == e + 1) by {
                lemma_evs_prefix(h, j + 2, m);
            }
        }
    }
}

// ---------------------------------------------------------------
// [M5-4] A segment as a Raft⁺ step
// ---------------------------------------------------------------

/// The durable length after a step of kind `kd` from durable length `d` stays within the new log.
pub proof fn lemma_kind_rule(kd: SK::StepKind, ds: RS::RaftDistributedState, i: int, s: LState, s_: LState, c: LConstants,
    sp: Seq<LRaftMessage>, d: int)
    requires SK::kind_holds(kd, ds, i, s, s_, c, sp), 0 <= s.commit_index <= s.log.len(), 0 <= d <= s.log.len(),
    ensures 0 <= durable_after(kd, s, s_, d) <= s_.log.len(),
{
    match kd {
        SK::StepKind::FollowerAppend { .. } => {},
        SK::StepKind::StaleAppend { term, prev, .. } => {
            assert(RA::LFollowerStaleAppend(s, s_, c, term, prev, sp));
            assert(s_.log == s.log);
        },
        SK::StepKind::InstallSnapshot { term, index, snap_term, prefix, .. } => {
            assert(RA::LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, sp));
            if s_ == s {
            } else if s_.log == s.log {
                assert(index <= s.log.len()) by {
                    if !(s.commit_index <= index <= s.log.len() && s.log[index - 1].term == snap_term) {
                        assert(s_.log == prefix);
                    }
                }
            } else {
                assert(s_.log == prefix);
            }
        },
        _ => {
            lemma_kind_log_kept(kd, ds, i, s, s_, c, sp);
        },
    }
}

/// The state a segment opened in, read where it closes: the state before it.
pub proof fn lemma_seg_state_at_close(l: Seq<GEntry>, c: LConstants, k: int)
    requires gc::node_cert_from::<RaftP>(init_state(), l, c), 0 <= k < gc::nsegs::<RaftP>(l),
    ensures ({
        let cc = gc::seg_hi::<RaftP>(l, k) - 1;
        &&& 0 <= cc < l.len()
        &&& core::is_close(l[cc])
        &&& seg_state(l.take(cc)) == pre_at(l, k)
    }),
{
    gc::lemma_seg_facts::<RaftP>(init_state(), l, c, k);
    gc::lemma_boundaries_adjacent::<RaftP>(l, k);
    core::lemma_boundaries_basic::<RaftP>(l);
    let lo = gc::seg_lo::<RaftP>(l, k);
    let cc = gc::seg_hi::<RaftP>(l, k) - 1;
    let lc = l.take(cc);
    assert forall|t: int| lo <= t < cc implies !core::is_close(#[trigger] l[t]) by {}
    if lo == 0 {
        gc::lemma_boundaries_no_close::<RaftP>(l, cc);
    } else {
        assert(core::is_boundary::<RaftP>(l, lo)) by { core::lemma_boundaries_closes::<RaftP>(l); }
        assert(core::is_close(l[lo - 1])) by { core::lemma_boundaries_closes::<RaftP>(l); }
        assert forall|t: int| lo - 1 < t < cc implies !core::is_close(#[trigger] l[t]) by {}
        gc::lemma_boundaries_last_close::<RaftP>(l, cc, lo - 1);
    }
    core::lemma_boundaries_basic::<RaftP>(lc);
    core::lemma_last_boundary_is_boundary::<RaftP>(lc);
    let lb = core::last_boundary::<RaftP>(lc);
    assert(core::boundaries::<RaftP>(lc).last() == lo);
    assert forall|t: int| lo <= t < lb implies core::is_mark(#[trigger] l[t]) by {
        assert(lc[t] == l[t]);
    }
    crate::ports::raftrs_crash_run::lemma_replay_marks(l, lo, lb);
    assert(lc.take(lb) =~= l.take(lb));
}

/// [T1] A send segment addresses another node: its one Send goes to the follower, and the log sends no append to
/// its own node (a snapshot send names another node itself).
pub proof fn lemma_seg_target_other(l: Seq<GEntry>, n: int, cfg0: Set<int>, i: int, k: int)
    requires rc::node_cert(l, n, cfg0, i), 0 <= k < gc::nsegs::<RaftP>(l), no_self_sends(l, i),
    ensures rc::seg_target(l, k) != Some(i),
{
    let c = rc::cluster_c(n, cfg0, i);
    gc::lemma_seg_facts::<RaftP>(init_state(), l, c, k);
    let label = gc::seg_label::<RaftP>(l, k);
    let lo = gc::seg_lo::<RaftP>(l, k);
    let hi = gc::seg_hi::<RaftP>(l, k);
    let sent = gc::seg_sent::<RaftP>(l, k);
    if let ActionLabel::SendAppendEntries { follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, leader_commit, read_ctx } = label {
        if follower == i {
            assert(RA::LSendAppendEntries(pre_at(l, k), gc::seg_post_from::<RaftP>(init_state(), l, k), c, follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, leader_commit, read_ctx, sent));
            assert(sent.len() == 1);
            let t = lemma_sends_nonempty(l, lo, hi);
            assert(t < hi - 1);
            let d = l[t]->Send_0;
            let m = l[t]->Send_1;
            assert(l[t] == GEntry::Send(d, m));
            rc::lemma_send_in_sends_between(l, lo, hi, t, d, m);
            assert(m == sent[0]);
            assert(self_send(l[t], i));
        }
    }
}

/// A non-empty send list has a Send entry in its range.
pub proof fn lemma_sends_nonempty(l: Seq<GEntry>, lo: int, hi: int) -> (t: int)
    requires 0 <= lo <= hi <= l.len(), core::sends_between::<RaftP>(l, lo, hi).len() > 0,
    ensures lo <= t < hi, l[t] is Send, hi >= 1 && core::is_close(l[hi - 1]) ==> t < hi - 1,
    decreases hi - lo,
{
    if l[hi - 1] is Send {
        hi - 1
    } else {
        lemma_sends_nonempty(l, lo, hi - 1)
    }
}

/// The step record of segment `k`: its own witnesses, and a kind they satisfy.
pub open spec fn kind_ok(kd: SK::StepKind, ds: RS::RaftDistributedState, i: int, s: LState, s_: LState, c: LConstants,
    sent: Seq<LRaftMessage>, rf: Option<int>, tg: Option<int>) -> bool {
    &&& SK::kind_holds(kd, ds, i, s, s_, c, sent)
    &&& (SK::kind_pkt(kd) is Some) == (rf is Some)
    &&& (SK::kind_pkt(kd) is Some ==> rf == Some(SK::kind_pkt(kd).unwrap().src))
    &&& (SK::kind_target(kd) is Some) == (tg is Some)
    &&& (SK::kind_target(kd) is Some ==> tg == SK::kind_target(kd))
}

pub open spec fn act_step(ds: RS::RaftDistributedState, n: int, cfg0: Set<int>, i: int, l: Seq<GEntry>, k: int) -> SK::Step {
    let c = rc::cluster_c(n, cfg0, i);
    let s = pre_at(l, k);
    let s_ = pre_at(l, k + 1);
    let sent = rc::seg_sent(l, k);
    let rf = rc::seg_recv(l, k);
    let tg = rc::seg_target(l, k);
    SK::Step { server_id: i, sent, received_from: rf, target: tg,
        kind: choose|kd: SK::StepKind| kind_ok(kd, ds, i, s, s_, c, sent, rf, tg) }
}

/// What a commit's record witnesses: a quorum counting the node up to `d`, and `d` at or below the commit index or
/// resting on the log (`certs::commit_witnessed`, unfolded).
pub open spec fn wit_body(l: Seq<GEntry>, s: LState, c: LConstants, nci: int, d: u64) -> bool {
    &&& commit_quorum_plus(s, c, nci, d as int)
    &&& (d as int <= s.commit_index
        || (d as int <= s.log.len() && persisted_ok_log(l, d, s.current_term, s.log[d - 1].term)))
}

/// The witnessed count of segment `k`'s commit (0 if none).
pub open spec fn wit_d(l: Seq<GEntry>, c: LConstants, k: int) -> int {
    let cc = gc::seg_hi::<RaftP>(l, k) - 1;
    let s = pre_at(l, k);
    let nci = commit_close_index(l[cc]);
    if exists|d: u64| wit_body(l.take(cc), s, c, nci, d) {
        (choose|d: u64| wit_body(l.take(cc), s, c, nci, d)) as int
    } else {
        0
    }
}

/// The durable length a step flushes to first: a campaign's whole log, a commit's witnessed count past the commit
/// index, else the durable length.
pub open spec fn act_pre(d: int, s: LState, kd: SK::StepKind, w: int) -> int {
    match kd {
        SK::StepKind::Timeout => s.log.len() as int,
        SK::StepKind::AdvanceCommit { .. } => if w > s.commit_index && w > d { w } else { d },
        _ => d,
    }
}

pub open spec fn act_plus_step(p: PlusState, n: int, cfg0: Set<int>, i: int, l: Seq<GEntry>, k: int) -> PlusStep {
    let st = act_step(p.ds, n, cfg0, i, l, k);
    let s = pre_at(l, k);
    let pre = act_pre(p.durable[i], s, st.kind, wit_d(l, rc::cluster_c(n, cfg0, i), k));
    PlusStep::Act { st, pre, post: durable_after(st.kind, s, pre_at(l, k + 1), pre) }
}

pub open spec fn act_next(p: PlusState, n: int, cfg0: Set<int>, i: int, l: Seq<GEntry>, k: int) -> PlusState {
    let ps = act_plus_step(p, n, cfg0, i, l, k);
    PlusState { ds: rc::ds_step_log(p.ds, n, cfg0, i, l, k), durable: p.durable.update(i, ps->Act_post) }
}

/// [M5-4] Segment `k` of an incarnation is one clean `Act` step of Raft⁺.
#[verifier::spinoff_prover]
pub proof fn lemma_act(p: PlusState, n: int, cfg0: Set<int>, u: Set<u64>, i: int, l: Seq<GEntry>, k: int)
    requires
        0 < n <= u64::MAX as int, rc::cfg0_ok(n, cfg0), rc::ds_inv(n, cfg0, p.ds), durable_inv(p),
        0 <= i < n, inc_ok(l, rc::cluster_c(n, cfg0, i), u), 0 <= k < gc::nsegs::<RaftP>(l),
        p.ds.server_states[i] == pre_at(l, k),
        rc::seg_recv(l, k) is Some ==> p.ds.network.contains(rc::seg_pkt(l, k, i)),
        0 <= pre_at(l, k).commit_index <= pre_at(l, k).log.len(),
        pre_at(l, k).config.finite(), pre_at(l, k).outgoing.finite(),
    ensures
        plus_step_ok(p, act_next(p, n, cfg0, i, l, k), act_plus_step(p, n, cfg0, i, l, k)),
        act_step(p.ds, n, cfg0, i, l, k).target != Some(i),
        kind_ok(act_step(p.ds, n, cfg0, i, l, k).kind, p.ds, i, pre_at(l, k), pre_at(l, k + 1), rc::cluster_c(n, cfg0, i),
            rc::seg_sent(l, k), rc::seg_recv(l, k), rc::seg_target(l, k)),
        durable_inv(act_next(p, n, cfg0, i, l, k)),
        rc::ds_inv(n, cfg0, act_next(p, n, cfg0, i, l, k).ds),
        act_next(p, n, cfg0, i, l, k).ds.server_states[i] == pre_at(l, k + 1),
        forall|j: int| 0 <= j < n && j != i ==> #[trigger] act_next(p, n, cfg0, i, l, k).ds.server_states[j] == p.ds.server_states[j]
            && act_next(p, n, cfg0, i, l, k).durable[j] == p.durable[j],
{
    let c = rc::cluster_c(n, cfg0, i);
    let ds = p.ds;
    let ds_ = rc::ds_step_log(ds, n, cfg0, i, l, k);
    let s = pre_at(l, k);
    let s_ = pre_at(l, k + 1);
    let sent = rc::seg_sent(l, k);
    let rf = rc::seg_recv(l, k);
    let tg = rc::seg_target(l, k);
    assert(inc_ok(l, c, u));
    assert(rc::node_cert(l, n, cfg0, i));
    rc::lemma_seg_net(ds, n, cfg0, i, l, k);
    rc::lemma_seg_action(ds, l, n, cfg0, i, k);
    assert(rc::seg_pre(l, k) == s);
    assert(rc::seg_post(l, k) == s_);
    let kd0 = SK::classify_step(ds, i, s, s_, c, sent, rf, tg);
    assert(kind_ok(kd0, ds, i, s, s_, c, sent, rf, tg));
    let st = act_step(ds, n, cfg0, i, l, k);
    assert(kind_ok(st.kind, ds, i, s, s_, c, sent, rf, tg));
    RS::lemma_action_produces_t_implies_atomic(ds, i, s, s_, c, sent, rf, tg);
    assert(ds.server_constants[i] == c);
    assert(ds.server_states[i] == s && ds_.server_states[i] == s_);
    assert(RS::ghost_step(ds, ds_, i, s, s_, c, sent));
    assert(st.sent == sent && st.received_from == rf && st.target == tg && st.server_id == i);
    assert(SK::kind_holds(st.kind, ds, i, s, s_, c, sent));
    assert(forall|j: int| #![trigger ds_.server_states[j]] 0 <= j < ds.num_servers && j != i ==> ds_.server_states[j] == ds.server_states[j]);
    assert(forall|pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt));
    assert forall|pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
        ds_.network.contains(pkt) && !ds.network.contains(pkt) implies {
            &&& pkt.src == st.server_id
            &&& 0 <= pkt.dst < ds.num_servers
            &&& (exists|x: int| 0 <= x < st.sent.len() && pkt.msg == st.sent[x])
            &&& RS::routed_msg(st.received_from, st.target, pkt)
        } by {
        let x = choose|x: int| 0 <= x < sent.len() && pkt.msg == #[trigger] sent[x];
        assert(0 <= x < st.sent.len() && pkt.msg == st.sent[x]);
    }
    assert(SK::step_ok(ds, ds_, st));
    rc::lemma_inv_wf(n, cfg0, ds);
    rc::lemma_inv_wf(n, cfg0, ds_);
    lemma_seg_target_other(l, n, cfg0, i, k);
    // the flush before the step and the guard
    let d = p.durable[i];
    let w = wit_d(l, c, k);
    let pre = act_pre(d, s, st.kind, w);
    assert(0 <= d <= s.log.len());
    if let SK::StepKind::AdvanceCommit { nci } = st.kind {
        assert(RA::LAdvanceCommitIndex(s, s_, c, nci, sent));
        gc::lemma_seg_facts::<RaftP>(init_state(), l, c, k);
        let label = gc::seg_label::<RaftP>(l, k);
        lemma_leader_commit_label(label, s, s_, c, sent);
        lemma_seg_state_at_close(l, c, k);
        let cc = gc::seg_hi::<RaftP>(l, k) - 1;
        assert(l[cc] == GEntry::Close(label));
        reveal(crate::ports::raftrs::certs::commits_ok);
        assert(is_commit_close(l[cc]));
        assert(commit_close_index(l[cc]) == nci);
        assert(commit_witnessed(l.take(cc), s, c, nci));
        let dw = choose|dw: u64| #![trigger commit_quorum_plus(s, c, nci, dw as int)] commit_quorum_plus(s, c, nci, dw as int)
            && (dw as int <= s.commit_index
                || (dw as int <= s.log.len() && persisted_ok_log(l.take(cc), dw, s.current_term, s.log[dw - 1].term)));
        assert(wit_body(l.take(cc), s, c, nci, dw));
        assert(wit_body(l.take(cc), s, c, nci, w as u64));
        assert(w >= 0);
        lemma_quorum_plus_mono(s, c, nci, w, pre);
        assert(plus_guard(st.kind, s, c, pre));
    }
    assert(d <= pre <= s.log.len());
    lemma_kind_rule(st.kind, ds, i, s, s_, c, sent, pre);
    let p_ = act_next(p, n, cfg0, i, l, k);
    assert(p_.ds == ds_);
    assert(act_ok(p, p_, st, pre, durable_after(st.kind, s, s_, pre)));
    assert forall|j: int| #![trigger p_.durable[j]] 0 <= j < p_.ds.num_servers implies
        0 <= p_.durable[j] <= p_.ds.server_states[j].log.len() by {
        if j != i {
            assert(p_.durable[j] == p.durable[j]);
            assert(p_.ds.server_states[j] == ds.server_states[j]);
        }
    }
}

// ---------------------------------------------------------------
// [M5-4] A crash and a restart as a Raft⁺ step
// ---------------------------------------------------------------

/// Incarnation `j`'s persisted certificate's state.
pub open spec fn p_view(h: Hist, j: int) -> LState { cert_at(h.incs[j], p_of(h, j)).view }

pub open spec fn restart_plus_step(h: Hist, i: int, j: int) -> PlusStep {
    let v = p_view(h, j);
    PlusStep::Restart { i, pre: v.log.len() as int, new_commit: v.commit_index, new_applied: v.conf_index }
}

pub open spec fn restart_next(p: PlusState, h: Hist, i: int, j: int) -> PlusState {
    let v = p_view(h, j);
    PlusState {
        ds: RS::RaftDistributedState { server_states: p.ds.server_states.update(i, restarted(v)), ..p.ds },
        durable: p.durable.update(i, v.log.len() as int),
    }
}

/// [M5-4] Incarnation `j`'s crash at its cut and the restart from its persisted certificate are one `Restart` step
/// of Raft⁺, given its durable length within the certificate's log (the fold's invariant) and the certificate's
/// global facts (RaftOR's invariant where the node was at it).
#[verifier::spinoff_prover]
pub proof fn lemma_restart(p: PlusState, n: int, cfg0: Set<int>, u: Set<u64>, i: int, h: Hist, j: int)
    requires
        0 < n <= u64::MAX as int, rc::cfg0_ok(n, cfg0), rc::ds_inv(n, cfg0, p.ds), durable_inv(p),
        0 <= i < n, hist_ok(h, rc::cluster_c(n, cfg0, i), u), 0 <= j < h.cuts.len(),
        p.ds.server_states[i] == replay(h.incs[j].take(h.cuts[j])),
        p.durable[i] <= p_view(h, j).log.len(),
        restart_global_ok(p_view(h, j), rc::cluster_c(n, cfg0, i)),
    ensures
        plus_step_ok(p, restart_next(p, h, i, j), restart_plus_step(h, i, j)),
        durable_inv(restart_next(p, h, i, j)),
        rc::ds_inv(n, cfg0, restart_next(p, h, i, j).ds),
        restart_next(p, h, i, j).ds.server_states[i] == restarted(p_view(h, j)),
        forall|jj: int| 0 <= jj < n && jj != i ==> #[trigger] restart_next(p, h, i, j).ds.server_states[jj] == p.ds.server_states[jj]
            && restart_next(p, h, i, j).durable[jj] == p.durable[jj],
{
    let c = rc::cluster_c(n, cfg0, i);
    let l = h.incs[j];
    let x = h.cuts[j];
    let v = p_view(h, j);
    let s = p.ds.server_states[i];
    assert(inc_ok(l, c, u));
    assert(crash_ok(h, j));
    lemma_restart_step(l, c, u, x);
    lemma_restart_log_replay(l.take(p_of(h, j)), mark_hs(l[p_of(h, j)]));
    assert(replay(restart_log(l.take(p_of(h, j)), mark_hs(l[p_of(h, j)]))) == restarted(v));
    assert(LRestartRS(s, restarted(v), c, v.log.len() as int, v.commit_index, v.conf_index, Seq::<LRaftMessage>::empty()));
    rc::lemma_inv_wf(n, cfg0, p.ds);
    assert(p.ds.server_constants[i] == c);
    let p_ = restart_next(p, h, i, j);
    assert(p_.ds.server_states[i] == restarted(v));
    if s.role is Follower {
        // a non-leader's cut is its persisted certificate
        assert(x == p_of(h, j));
        assert(s == v);
    }
    assert(restart_ok(p, p_, i, v.log.len() as int, v.commit_index, v.conf_index));
    assert forall|jj: int| #![trigger p_.durable[jj]] 0 <= jj < p_.ds.num_servers implies
        0 <= p_.durable[jj] <= p_.ds.server_states[jj].log.len() by {
        if jj != i {
            assert(p_.durable[jj] == p.durable[jj]);
        }
    }
    assert forall|pkt: LRaftPacket| #[trigger] p_.ds.network.contains(pkt) implies 0 <= pkt.src < n && 0 <= pkt.dst < n by {
        assert(p.ds.network.contains(pkt));
    }
}

// ---------------------------------------------------------------
// [M5-4] Helpers for the fold
// ---------------------------------------------------------------

/// Within one term, a step between campaigning states is no campaign and keeps the durable length.
pub proof fn lemma_stretch_kind(kd: SK::StepKind, ds: RS::RaftDistributedState, i: int, s: LState, s_: LState, c: LConstants,
    sp: Seq<LRaftMessage>, d: int)
    requires SK::kind_holds(kd, ds, i, s, s_, c, sp), campaigning(s), campaigning(s_), s_.current_term == s.current_term,
    ensures durable_after(kd, s, s_, d) == d, !(kd is Timeout),
{
    match kd {
        SK::StepKind::Timeout => {},
        SK::StepKind::FollowerAppend { .. } => {},
        SK::StepKind::StaleAppend { .. } => {},
        SK::StepKind::InstallSnapshot { .. } => {},
        _ => {},
    }
}

/// A commit segment's record: the witnessed count the fold flushes to.
pub proof fn lemma_wit(l: Seq<GEntry>, n: int, cfg0: Set<int>, u: Set<u64>, i: int, k: int, nci: int)
    requires
        inc_ok(l, rc::cluster_c(n, cfg0, i), u), 0 <= k < gc::nsegs::<RaftP>(l),
        RA::LAdvanceCommitIndex(pre_at(l, k), pre_at(l, k + 1), rc::cluster_c(n, cfg0, i), nci, rc::seg_sent(l, k)),
    ensures ({
        let c = rc::cluster_c(n, cfg0, i);
        let cc = gc::seg_hi::<RaftP>(l, k) - 1;
        &&& 0 <= cc < l.len()
        &&& forall|t: int| gc::seg_lo::<RaftP>(l, k) <= t < cc ==> !core::is_close(#[trigger] l[t])
        &&& wit_d(l, c, k) >= 0
        &&& wit_body(l.take(cc), pre_at(l, k), c, nci, wit_d(l, c, k) as u64)
        &&& nci > pre_at(l, k).commit_index
    }),
{
    let c = rc::cluster_c(n, cfg0, i);
    let s = pre_at(l, k);
    let s_ = pre_at(l, k + 1);
    let sent = rc::seg_sent(l, k);
    gc::lemma_seg_facts::<RaftP>(init_state(), l, c, k);
    gc::lemma_boundaries_adjacent::<RaftP>(l, k);
    let label = gc::seg_label::<RaftP>(l, k);
    assert(gc::seg_post_from::<RaftP>(init_state(), l, k) == s_);
    lemma_leader_commit_label(label, s, s_, c, sent);
    lemma_seg_state_at_close(l, c, k);
    let cc = gc::seg_hi::<RaftP>(l, k) - 1;
    assert(l[cc] == GEntry::Close(label));
    reveal(crate::ports::raftrs::certs::commits_ok);
    assert(is_commit_close(l[cc]));
    assert(commit_close_index(l[cc]) == nci);
    assert(commit_witnessed(l.take(cc), s, c, nci));
    let dw = choose|dw: u64| #![trigger commit_quorum_plus(s, c, nci, dw as int)] commit_quorum_plus(s, c, nci, dw as int)
        && (dw as int <= s.commit_index
            || (dw as int <= s.log.len() && persisted_ok_log(l.take(cc), dw, s.current_term, s.log[dw - 1].term)));
    assert(wit_body(l.take(cc), s, c, nci, dw));
}

/// Two logs that share a closed prefix agree on the states before its segments.
pub proof fn lemma_pre_at_common(l1: Seq<GEntry>, l2: Seq<GEntry>, m: int, k: int)
    requires
        0 <= m <= l1.len(), m <= l2.len(), l1.take(m) == l2.take(m), core::fully_closed::<RaftP>(l1.take(m)),
        0 <= k <= gc::nsegs::<RaftP>(l1.take(m)),
    ensures pre_at(l1, k) == pre_at(l2, k),
{
    gc::lemma_boundaries_take::<RaftP>(l1, m);
    gc::lemma_boundaries_take::<RaftP>(l2, m);
    core::lemma_boundaries_basic::<RaftP>(l1.take(m));
    let bs = core::boundaries::<RaftP>(l1.take(m));
    let b = bs[k];
    assert(core::boundaries::<RaftP>(l1)[k] == b);
    assert(core::boundaries::<RaftP>(l2)[k] == b);
    assert(0 <= b <= m);
    assert(l1.take(b) =~= l1.take(m).take(b));
    assert(l2.take(b) =~= l2.take(m).take(b));
}

/// A restart log has one segment more than the certificate it restarts from.
pub proof fn lemma_nsegs_restart_log(prev: Seq<GEntry>, hs: crate::ports::raftrs::eraftpb::HardState)
    ensures gc::nsegs::<RaftP>(restart_log(prev, hs)) == gc::nsegs::<RaftP>(prev) + 1,
{
    let r = restart_log(prev, hs);
    let l1 = prev.push(crate::ports::raftrs::certs::ready_mark_of(hs, 0));
    let l2 = l1.push(crate::ports::raftrs::certs::persisted_mark_of(0));
    let l3 = l2.push(GEntry::Tick);
    let l4 = l3.push(GEntry::Set(crate::protocol::Raft::ghost_log::LogField::Role,
        crate::protocol::Raft::ghost_log::LogValue::VRole(LServerRole::Follower)));
    let l5 = l4.push(GEntry::Set(crate::protocol::Raft::ghost_log::LogField::VotesGranted,
        crate::protocol::Raft::ghost_log::LogValue::VIntSet(Set::<int>::empty())));
    let l6 = l5.push(GEntry::Set(crate::protocol::Raft::ghost_log::LogField::PendingReads,
        crate::protocol::Raft::ghost_log::LogValue::VReads(Seq::<LReadReq>::empty())));
    let l7 = l6.push(GEntry::Set(crate::protocol::Raft::ghost_log::LogField::ServedCtxs,
        crate::protocol::Raft::ghost_log::LogValue::VIntSet(Set::<int>::empty())));
    assert(r == l7.push(GEntry::Close(ActionLabel::StepAside)));
    assert(l1.drop_last() =~= prev);
    assert(l2.drop_last() =~= l1);
    assert(l3.drop_last() =~= l2);
    assert(l4.drop_last() =~= l3);
    assert(l5.drop_last() =~= l4);
    assert(l6.drop_last() =~= l5);
    assert(l7.drop_last() =~= l6);
    assert(r.drop_last() =~= l7);
    assert(core::boundaries::<RaftP>(l1) == core::boundaries::<RaftP>(prev));
    assert(core::boundaries::<RaftP>(l2) == core::boundaries::<RaftP>(l1));
    assert(core::boundaries::<RaftP>(l3) == core::boundaries::<RaftP>(l2));
    assert(core::boundaries::<RaftP>(l4) == core::boundaries::<RaftP>(l3));
    assert(core::boundaries::<RaftP>(l5) == core::boundaries::<RaftP>(l4));
    assert(core::boundaries::<RaftP>(l6) == core::boundaries::<RaftP>(l5));
    assert(core::boundaries::<RaftP>(l7) == core::boundaries::<RaftP>(l6));
    assert(core::boundaries::<RaftP>(r) == core::boundaries::<RaftP>(l7).push(r.len() as int));
}

/// The fold's initial state is Raft⁺'s.
pub proof fn lemma_plus_init_ok(n: int, cfg0: Set<int>)
    requires 0 < n <= u64::MAX as int, rc::cfg0_ok(n, cfg0),
    ensures ({
        let p = PlusState { ds: rc::ds_init_c(n, cfg0), durable: Seq::new(n as nat, |j: int| 0int) };
        &&& plus_init(p)
        &&& rc::ds_inv(n, cfg0, p.ds)
        &&& durable_inv(p)
    }),
{
    let ds = rc::ds_init_c(n, cfg0);
    assert(rc::ds_inv(n, cfg0, ds));
    rc::lemma_inv_wf(n, cfg0, ds);
    assert forall|i: int| #![trigger ds.server_states[i]] #![trigger ds.server_constants[i]] 0 <= i < n implies
        RA::LInit(ds.server_states[i], ds.server_constants[i]) by {
        crate::protocol::Raft::ghost_log::lemma_init_state_satisfies_linit(rc::cluster_c(n, cfg0, i));
    }
}

// ---------------------------------------------------------------
// [M5-6] The bridge: the port's logs are incarnations
// ---------------------------------------------------------------

impl<T: crate::ports::raftrs::storage::Storage> crate::ports::raftrs::Raft<T> {
    /// At any handler boundary the node's ghost log is an incarnation the crash composition accepts, for the
    /// cluster of its universe (the constants `theorem_compose` uses: `lemma_node_cert`).
    pub proof fn lemma_inc_ok(&self)
        requires self.inv(),
        ensures
            inc_ok(self.log@@, self.c@, self.universe()),
            self.c@ == rc::cluster_c(self.universe().len() as int,
                crate::ports::raftrs::coupling::idx_view(self.universe(), self.universe()),
                crate::ports::raftrs::coupling::rank(self.universe(), self.r.id)),
    {
        self.lemma_node_cert();
        crate::ports::raftrs::certs::lemma_b45_parts(self.log@@, self.c@.my_id, self.tv.term, self.tv.vote, self.tv.pending);
    }
}

} // verus!
