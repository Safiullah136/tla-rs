//! [B45, M2a] raft-rs with crashes: a restart step, and a log protocol that has it
//! (docs/ghost-log/raftrs/b45.md §3a).
//!
//! raft-rs's own log protocol (`RaftP`, `ghost_log.rs`) has the raft-rs `LState` as its state and
//! `LNextAtomic` as its `next`, which has no crash: a node's log never shrinks. A leader that sends entries
//! before persisting them (B45) and then crashes comes back with the stored prefix while its followers keep
//! the rest. Its history needs a step that cuts the log back to what was stored.
//!
//! - `LRestartRS` is that step: RaftOR's `LRestart` with `resume == false` (S8-2, S8-3), projected onto
//!   raft-rs's fields. The log is cut at the durable length, the saved commit index and applied index are
//!   taken, term and vote are kept, the role is Follower, and the votes, progress and reads are forgotten.
//!   The applied configuration is recomputed from the applied prefix.
//! - `RaftPlusP` is the log protocol with it: raft-rs's state, fields, values, messages and marks, the labels
//!   `Raft(l)` for raft-rs's and one `Restart`, and `next` = `LNextAtomic` or a restart. The port keeps recording
//!   `RaftP` logs. The composition maps them into `RaftPlusP` logs (`embed_log`) and splices a restart segment in
//!   at a crash. Embedding keeps replay, boundaries and sends, and a `RaftP`-certified log stays certified
//!   (`lemma_embed_log_inv`).
//!
//! The durable length is a parameter of the restart label. The composition ties it to what the node had
//! persisted, so it is not checked here. The safety of runs with restarts comes from RaftOR through the
//! subsumption (M3), not from raft-rs's safety proof.
use vstd::prelude::*;
use crate::protocol::ghost_log_core as core;
use crate::protocol::ghost_log_core::{Entry, LogProtocol};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::{prefix_config, last_conf_index, voters_of, quorum_ok, majority_of, majority, stable};
use crate::protocol::Raft::raft_refinement::LNextAtomic;
use crate::protocol::Raft::ghost_log::{RaftP, ActionLabel, LogField, LogValue, LMark, init_state, apply_set, action_holds,
    label_compatible, dst_ok};

verus! {

/// Position `j` of `log` (1-based) holds a configuration entry.
pub open spec fn conf_entry_rs(log: Seq<LLogEntry>, j: int) -> bool {
    1 <= j <= log.len() && !(log[j - 1].change is NoChange)
}

/// K13 for raft-rs: every configuration entry of `log` that another one follows lies within `commit` (RaftOR's
/// `superseded_conf_committed`). raft-rs proposes a configuration change only once the previous one is applied,
/// so at most the last configuration entry is uncommitted (the port's obligation, M4).
pub open spec fn superseded_conf_committed_rs(log: Seq<LLogEntry>, commit: int) -> bool {
    forall |j1: int, j2: int| #![trigger conf_entry_rs(log, j1), conf_entry_rs(log, j2)]
        conf_entry_rs(log, j1) && conf_entry_rs(log, j2) && j1 < j2 ==> commit >= j1
}

/// A crash and a restart of a raft-rs node (RaftOR's `LRestart`, `resume == false`, on raft-rs's fields).
/// - `durable_len`: the length of the log the store kept;
/// - `new_commit`: the saved committed index (the hard state's commit, or a LightReady's), within the stored log;
/// - `new_applied`: the applied index the node restarts with (`Config::applied`), with the configuration stored
///   at apply time (B47): the last configuration entry at or below it.
pub open spec fn LRestartRS(
    s: LState, s_: LState, c: LConstants, durable_len: int, new_commit: int, new_applied: int, sent: Seq<LRaftMessage>,
) -> bool {
    let dlog = s.log.take(durable_len);
    let k = last_conf_index(dlog.take(new_applied));
    &&& 0 <= durable_len <= s.log.len()
    &&& 0 <= new_applied <= new_commit <= s.commit_index
    &&& new_commit <= durable_len
    &&& superseded_conf_committed_rs(dlog, new_commit)
    &&& s_ == (LState {
        current_term: s.current_term,
        role: LServerRole::Follower,
        has_voted: s.has_voted,
        voted_for: s.voted_for,
        log: dlog,
        commit_index: new_commit,
        votes_granted: Set::<int>::empty(),
        match_index: s_.match_index,   // [B45, M1c] a follower's replication progress is unused: any
        next_index: s_.next_index,
        config: prefix_config(c, dlog.take(k)).0,
        outgoing: prefix_config(c, dlog.take(k)).1,
        conf_index: k,
        pending_reads: Seq::<LReadReq>::empty(),
        served_ctxs: Set::<int>::empty(),
    })
    &&& sent == Seq::<LRaftMessage>::empty()
}

/// [B45] The servers that have the log up to `idx`, among the voters, the node itself only up to its durable length
/// `d` (RaftOR's `replicator_set`; raft-rs: the leader's own progress has `matched == persisted`).
pub open spec fn replicator_set_plus(s: LState, c: LConstants, idx: int, d: int) -> Set<int> {
    voters_of(s).filter(|v: int|
        (v == c.my_id && idx <= d)
        || (s.match_index.contains_key(v as u64) && s.match_index[v as u64] as int >= idx)
    )
}

/// [B45] A commit the node may make with durable length `d`: a quorum of its applied configuration has `idx`, the
/// node counting only up to `d`.
pub open spec fn commit_quorum_plus(s: LState, c: LConstants, idx: int, d: int) -> bool {
    quorum_ok(replicator_set_plus(s, c, idx, d), s.config, s.outgoing)
}

// ---------------------------------------------------------------
// [B45, M4] What a candidate or a leader of one term does to its log (the restart cut)
// ---------------------------------------------------------------

/// [B45, M5] Counting the node up to more (or, when it was not counted, up to anything) keeps the commit quorum.
pub proof fn lemma_quorum_plus_mono(s: LState, c: LConstants, idx: int, d: int, d2: int)
    requires
        commit_quorum_plus(s, c, idx, d), d <= d2 || d < idx,
        s.config.finite(), s.outgoing.finite(),
    ensures commit_quorum_plus(s, c, idx, d2),
{
    let q1 = replicator_set_plus(s, c, idx, d);
    let q2 = replicator_set_plus(s, c, idx, d2);
    assert(q1.subset_of(q2));
    assert(q1.intersect(s.config).subset_of(q2.intersect(s.config)));
    vstd::set_lib::lemma_len_subset(q1.intersect(s.config), q2.intersect(s.config));
    assert(q1.intersect(s.outgoing).subset_of(q2.intersect(s.outgoing)));
    vstd::set_lib::lemma_len_subset(q1.intersect(s.outgoing), q2.intersect(s.outgoing));
}

/// `a` is a prefix of `b`.
pub open spec fn log_prefix(a: Seq<LLogEntry>, b: Seq<LLogEntry>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|k: int| 0 <= k < a.len() ==> #[trigger] b[k] == a[k]
}

pub open spec fn campaigning(s: LState) -> bool {
    s.role is Candidate || s.role is Leader
}

/// Within a term, only a candidate or a leader becomes a candidate or a leader (a campaign raises the term).
pub proof fn lemma_step_campaigning_back(s: LState, s_: LState, c: LConstants)
    requires LNextAtomic(s, s_, c), s_.current_term == s.current_term, campaigning(s_),
    ensures campaigning(s),
{
}

/// Within a term, a candidate or a leader that stays one only appends to its log.
pub proof fn lemma_step_campaigning_log(s: LState, s_: LState, c: LConstants)
    requires LNextAtomic(s, s_, c), s_.current_term == s.current_term, campaigning(s), campaigning(s_),
    ensures log_prefix(s.log, s_.log),
{
}

/// raft-rs's labels, and the restart.
pub enum PlusLabel {
    Raft(ActionLabel),
    Restart { durable_len: int, new_commit: int, new_applied: int },
}

pub open spec fn plus_action_holds(label: PlusLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>) -> bool {
    match label {
        PlusLabel::Raft(l) => action_holds(l, s, s_, c, sent),
        PlusLabel::Restart { durable_len, new_commit, new_applied } =>
            LRestartRS(s, s_, c, durable_len, new_commit, new_applied, sent),
    }
}

/// One node step of raft-rs with crashes: a raft-rs atomic step or a restart.
pub open spec fn LNextPlus(s: LState, s_: LState, c: LConstants) -> bool {
    ||| LNextAtomic(s, s_, c)
    ||| exists |dl: int, nc: int, na: int| LRestartRS(s, s_, c, dl, nc, na, Seq::<LRaftMessage>::empty())
}

/// raft-rs with crashes as an instance of the core.
pub struct RaftPlusP;

impl LogProtocol for RaftPlusP {
    type State = LState;
    type Field = LogField;
    type Value = LogValue;
    type Label = PlusLabel;
    type Msg = LRaftMessage;
    type Consts = LConstants;
    type Mark = LMark;
    open spec fn mark_expose(m: LMark) -> bool { <RaftP as LogProtocol>::mark_expose(m) }

    open spec fn init() -> LState { init_state() }
    open spec fn apply(s: LState, f: LogField, v: LogValue) -> LState { apply_set(s, f, v) }
    open spec fn enabled(s: LState, e: Entry<RaftPlusP>) -> bool { true }
    open spec fn action_holds(label: PlusLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>) -> bool {
        plus_action_holds(label, s, s_, c, sent)
    }
    open spec fn init_ok(s: LState, c: LConstants) -> bool { <RaftP as LogProtocol>::init_ok(s, c) }
    open spec fn next(s: LState, s_: LState, c: LConstants) -> bool { LNextPlus(s, s_, c) }
    proof fn lemma_init_ok(c: LConstants) { <RaftP as LogProtocol>::lemma_init_ok(c); }
    proof fn lemma_action_next(label: PlusLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>) {
        match label {
            PlusLabel::Raft(l) => { <RaftP as LogProtocol>::lemma_action_next(l, s, s_, c, sent); },
            PlusLabel::Restart { durable_len, new_commit, new_applied } => {
                assert(LRestartRS(s, s_, c, durable_len, new_commit, new_applied, Seq::<LRaftMessage>::empty()));
            },
        }
    }
}

/// The log-shape conditions: raft-rs's for its labels; a restart is spontaneous (a `Tick` opens it) and sends
/// nothing.
impl crate::protocol::ghost_log_local::LocalInv for RaftPlusP {
    open spec fn label_compatible(label: PlusLabel, trigger: Option<Entry<RaftPlusP>>) -> bool {
        match label {
            PlusLabel::Raft(l) => label_compatible(l, unembed_trigger(trigger)),
            PlusLabel::Restart { .. } => trigger == Some(Entry::<RaftPlusP>::Tick),
        }
    }
    open spec fn dst_ok(label: PlusLabel, trigger: Option<Entry<RaftPlusP>>, dst: int) -> bool {
        match label {
            PlusLabel::Raft(l) => dst_ok(l, unembed_trigger(trigger), dst),
            PlusLabel::Restart { .. } => false,
        }
    }
}

/// Within a term, a leader never becomes a candidate again.
pub proof fn lemma_step_leader_not_candidate(s: LState, s_: LState, c: LConstants)
    requires LNextAtomic(s, s_, c), s_.current_term == s.current_term, s.role is Leader,
    ensures !(s_.role is Candidate),
{
}

/// Within a term, a candidate that stays campaigning keeps its log (a candidate appends nothing; becoming leader
/// keeps the log, the leader's first entry is a step of its own).
pub proof fn lemma_step_candidate_log(s: LState, s_: LState, c: LConstants)
    requires LNextAtomic(s, s_, c), s_.current_term == s.current_term, s.role is Candidate, campaigning(s_),
    ensures s_.log == s.log,
{
}

/// Within a term, what a campaigning node appends carries that term.
pub proof fn lemma_step_campaigning_tail(s: LState, s_: LState, c: LConstants)
    requires LNextAtomic(s, s_, c), s_.current_term == s.current_term, campaigning(s), campaigning(s_),
    ensures forall|k: int| s.log.len() <= k < s_.log.len() ==> (#[trigger] s_.log[k]).term == s.current_term,
{
}

/// [B45, M5] The terms in a state's log are at most its term (RaftOR's `CurrentTermGeLogTerms`, at the state's lift).
pub open spec fn terms_bounded(s: LState) -> bool {
    forall|k: int| 0 <= k < s.log.len() ==> (#[trigger] s.log[k]).term <= s.current_term
}

/// [B45, M5] What a restart needs of the persisted certificate's state `v` besides the logs (RaftOR's invariant at
/// its lift): K13, and the configuration it applied is its log's at its configuration index.
pub open spec fn restart_global_ok(v: LState, c: LConstants) -> bool {
    &&& superseded_conf_committed_rs(v.log, v.commit_index)
    &&& 0 <= v.conf_index <= v.commit_index <= v.log.len()
    &&& last_conf_index(v.log.take(v.conf_index)) == v.conf_index
    &&& v.config == prefix_config(c, v.log.take(v.conf_index)).0
    &&& v.outgoing == prefix_config(c, v.log.take(v.conf_index)).1
}

/// [B45, M5] A leader's commit index rises only by an `AdvanceCommitIndex` segment (whose witnessed count the port
/// records, `certs::commits_ok`).
pub proof fn lemma_leader_commit_label(label: ActionLabel, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>)
    requires
        action_holds(label, s, s_, c, sent), s.role is Leader, s_.role is Leader, s_.current_term == s.current_term,
        s_.commit_index > s.commit_index,
    ensures label == (ActionLabel::AdvanceCommitIndex { new_commit_index: s_.commit_index }),
{
}

/// A step never lowers the commit index (every update is a maximum or a raise).
pub proof fn lemma_step_commit_monotone(s: LState, s_: LState, c: LConstants)
    requires LNextAtomic(s, s_, c),
    ensures s.commit_index <= s_.commit_index,
{
}

// ---------------------------------------------------------------
// [B45, M5] The chain of a certified log: segment pre-states
// ---------------------------------------------------------------

/// The state before segment `k` of a certified log (the state at its end for `k == nsegs`).
pub open spec fn pre_at(log: Seq<Entry<RaftP>>, k: int) -> LState {
    gc::seg_pre_from::<RaftP>(init_state(), log, k)
}

/// Segment `k` is one step from `pre_at(k)` to `pre_at(k + 1)`.
pub proof fn lemma_seg_step(log: Seq<Entry<RaftP>>, c: LConstants, k: int)
    requires gc::node_cert_from::<RaftP>(init_state(), log, c), 0 <= k < gc::nsegs::<RaftP>(log),
    ensures LNextAtomic(pre_at(log, k), pre_at(log, k + 1), c),
{
    gc::lemma_seg_facts::<RaftP>(init_state(), log, c, k);
    let s = pre_at(log, k);
    let s_ = gc::seg_post_from::<RaftP>(init_state(), log, k);
    assert(s_ == pre_at(log, k + 1));
    <RaftP as LogProtocol>::lemma_action_next(gc::seg_label::<RaftP>(log, k), s, s_, c, gc::seg_sent::<RaftP>(log, k));
}

/// The term and the commit index only grow along a certified log.
pub proof fn lemma_range_monotone(log: Seq<Entry<RaftP>>, c: LConstants, k1: int, k2: int)
    requires gc::node_cert_from::<RaftP>(init_state(), log, c), 0 <= k1 <= k2 <= gc::nsegs::<RaftP>(log),
    ensures
        pre_at(log, k1).current_term <= pre_at(log, k2).current_term,
        pre_at(log, k1).commit_index <= pre_at(log, k2).commit_index,
    decreases k2 - k1,
{
    if k1 < k2 {
        lemma_seg_step(log, c, k1);
        crate::protocol::Raft::refinement_proof::invariants::lemma_lnext_term_monotone(pre_at(log, k1), pre_at(log, k1 + 1), c);
        lemma_step_commit_monotone(pre_at(log, k1), pre_at(log, k1 + 1), c);
        lemma_range_monotone(log, c, k1 + 1, k2);
    }
}

/// Within one term, a node campaigning at segment `k2` campaigned from `k1` on, and its log and commit index only
/// grew (the chain a leader's restart cut rests on, b45.md §3c).
pub proof fn lemma_chain(log: Seq<Entry<RaftP>>, c: LConstants, k1: int, k2: int)
    requires
        gc::node_cert_from::<RaftP>(init_state(), log, c),
        0 <= k1 <= k2 <= gc::nsegs::<RaftP>(log),
        pre_at(log, k2).current_term == pre_at(log, k1).current_term,
        campaigning(pre_at(log, k2)),
    ensures
        campaigning(pre_at(log, k1)),
        log_prefix(pre_at(log, k1).log, pre_at(log, k2).log),
        pre_at(log, k1).commit_index <= pre_at(log, k2).commit_index,
    decreases k2 - k1,
{
    if k1 < k2 {
        let s = pre_at(log, k1);
        let s1 = pre_at(log, k1 + 1);
        let s2 = pre_at(log, k2);
        lemma_seg_step(log, c, k1);
        crate::protocol::Raft::refinement_proof::invariants::lemma_lnext_term_monotone(s, s1, c);
        lemma_step_commit_monotone(s, s1, c);
        lemma_range_monotone(log, c, k1 + 1, k2);
        assert(s1.current_term == s.current_term);
        lemma_chain(log, c, k1 + 1, k2);
        lemma_step_campaigning_back(s, s1, c);
        lemma_step_campaigning_log(s, s1, c);
        assert(log_prefix(s.log, s2.log)) by {
            assert forall|j: int| 0 <= j < s.log.len() implies #[trigger] s2.log[j] == s.log[j] by {
                assert(s1.log[j] == s.log[j]);
                assert(s2.log[j] == s1.log[j]);
            }
        }
    }
}

/// Within one term ending campaigning, what was appended from `k1` to `k2` carries the term.
pub proof fn lemma_chain_tail(log: Seq<Entry<RaftP>>, c: LConstants, k1: int, k2: int)
    requires
        gc::node_cert_from::<RaftP>(init_state(), log, c),
        0 <= k1 <= k2 <= gc::nsegs::<RaftP>(log),
        pre_at(log, k2).current_term == pre_at(log, k1).current_term,
        campaigning(pre_at(log, k2)),
    ensures
        forall|k: int| pre_at(log, k1).log.len() <= k < pre_at(log, k2).log.len() ==>
            (#[trigger] pre_at(log, k2).log[k]).term == pre_at(log, k1).current_term,
    decreases k2 - k1,
{
    if k1 < k2 {
        let s = pre_at(log, k1);
        let s1 = pre_at(log, k1 + 1);
        let s2 = pre_at(log, k2);
        lemma_seg_step(log, c, k1);
        crate::protocol::Raft::refinement_proof::invariants::lemma_lnext_term_monotone(s, s1, c);
        lemma_range_monotone(log, c, k1 + 1, k2);
        assert(s1.current_term == s.current_term);
        lemma_chain(log, c, k1 + 1, k2);
        lemma_chain_tail(log, c, k1 + 1, k2);
        lemma_step_campaigning_back(s, s1, c);
        lemma_step_campaigning_tail(s, s1, c);
        assert forall|k: int| s.log.len() <= k < s2.log.len() implies (#[trigger] s2.log[k]).term == s.current_term by {
            if k < s1.log.len() {
                assert(s2.log[k] == s1.log[k]);
                assert(s1.log[k].term == s.current_term);
            }
        }
    }
}

/// Within one term, a node that is a candidate at `k2` was one from `k1` on, with the same log.
pub proof fn lemma_chain_candidate(log: Seq<Entry<RaftP>>, c: LConstants, k1: int, k2: int)
    requires
        gc::node_cert_from::<RaftP>(init_state(), log, c),
        0 <= k1 <= k2 <= gc::nsegs::<RaftP>(log),
        pre_at(log, k2).current_term == pre_at(log, k1).current_term,
        pre_at(log, k2).role is Candidate,
    ensures pre_at(log, k1).role is Candidate, pre_at(log, k1).log == pre_at(log, k2).log,
    decreases k2 - k1,
{
    if k1 < k2 {
        let s = pre_at(log, k1);
        let s1 = pre_at(log, k1 + 1);
        lemma_seg_step(log, c, k1);
        crate::protocol::Raft::refinement_proof::invariants::lemma_lnext_term_monotone(s, s1, c);
        lemma_range_monotone(log, c, k1 + 1, k2);
        assert(s1.current_term == s.current_term);
        lemma_chain_candidate(log, c, k1 + 1, k2);
        lemma_step_campaigning_back(s, s1, c);
        if s.role is Leader {
            lemma_step_leader_not_candidate(s, s1, c);
        }
        lemma_step_candidate_log(s, s1, c);
    }
}

// ---------------------------------------------------------------
// The embedding of raft-rs logs
// ---------------------------------------------------------------

pub open spec fn embed_entry(e: Entry<RaftP>) -> Entry<RaftPlusP> {
    match e {
        Entry::Recv(src, m) => Entry::Recv(src, m),
        Entry::Tick => Entry::Tick,
        Entry::Set(f, v) => Entry::Set(f, v),
        Entry::Send(dst, m) => Entry::Send(dst, m),
        Entry::Close(l) => Entry::Close(PlusLabel::Raft(l)),
        Entry::Expose(m) => Entry::Expose(m),
        Entry::Confirm(m) => Entry::Confirm(m),
    }
}

/// A trigger of the embedded log, back in raft-rs's terms (triggers are openers: `Recv` or `Tick`).
pub open spec fn unembed_trigger(t: Option<Entry<RaftPlusP>>) -> Option<Entry<RaftP>> {
    match t {
        Some(Entry::Recv(src, m)) => Some(Entry::<RaftP>::Recv(src, m)),
        Some(Entry::Tick) => Some(Entry::<RaftP>::Tick),
        Some(Entry::Set(f, v)) => Some(Entry::<RaftP>::Set(f, v)),
        Some(Entry::Send(dst, m)) => Some(Entry::<RaftP>::Send(dst, m)),
        Some(Entry::Expose(m)) => Some(Entry::<RaftP>::Expose(m)),
        Some(Entry::Confirm(m)) => Some(Entry::<RaftP>::Confirm(m)),
        Some(Entry::Close(PlusLabel::Raft(l))) => Some(Entry::<RaftP>::Close(l)),
        Some(Entry::Close(PlusLabel::Restart { .. })) => None,
        None => None,
    }
}

pub open spec fn embed_log(log: Seq<Entry<RaftP>>) -> Seq<Entry<RaftPlusP>> {
    log.map_values(|e: Entry<RaftP>| embed_entry(e))
}

pub proof fn lemma_embed_take(log: Seq<Entry<RaftP>>, k: int)
    requires 0 <= k <= log.len(),
    ensures embed_log(log.take(k)) == embed_log(log).take(k),
{
    assert(embed_log(log.take(k)) =~= embed_log(log).take(k));
}

pub proof fn lemma_embed_drop_last(log: Seq<Entry<RaftP>>)
    requires log.len() > 0,
    ensures embed_log(log.drop_last()) == embed_log(log).drop_last(), embed_log(log).last() == embed_entry(log.last()),
{
    assert(embed_log(log.drop_last()) =~= embed_log(log).drop_last());
}

/// Embedding keeps the replay (only `Set` entries count, and they are kept).
pub proof fn lemma_embed_replay(s0: LState, log: Seq<Entry<RaftP>>)
    ensures core::replay_from::<RaftPlusP>(s0, embed_log(log)) == core::replay_from::<RaftP>(s0, log),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_embed_drop_last(log);
        lemma_embed_replay(s0, log.drop_last());
    }
}

/// Embedding keeps the sends.
pub proof fn lemma_embed_sends(log: Seq<Entry<RaftP>>, lo: int, hi: int)
    requires 0 <= lo, hi <= log.len(),
    ensures core::sends_between::<RaftPlusP>(embed_log(log), lo, hi) == core::sends_between::<RaftP>(log, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        lemma_embed_sends(log, lo, hi - 1);
    }
}

/// Embedding keeps the boundaries (they depend only on which entries are closes and marks).
pub proof fn lemma_embed_boundary(log: Seq<Entry<RaftP>>, k: int)
    ensures core::is_boundary::<RaftPlusP>(embed_log(log), k) == core::is_boundary::<RaftP>(log, k),
    decreases k,
{
    if k > 0 && k <= log.len() {
        lemma_embed_boundary(log, k - 1);
    }
}

pub proof fn lemma_embed_last_boundary(log: Seq<Entry<RaftP>>)
    ensures core::last_boundary::<RaftPlusP>(embed_log(log)) == core::last_boundary::<RaftP>(log),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_embed_drop_last(log);
        lemma_embed_last_boundary(log.drop_last());
    }
}

pub proof fn lemma_embed_adjacent(log: Seq<Entry<RaftP>>, i: int, j: int)
    ensures core::adjacent_boundaries::<RaftPlusP>(embed_log(log), i, j) == core::adjacent_boundaries::<RaftP>(log, i, j),
{
    lemma_embed_boundary(log, i);
    let el = embed_log(log);
    if 0 <= i && i < j <= log.len() {
        assert(el[j - 1] == embed_entry(log[j - 1]));
        if forall|k: int| i <= k < j - 1 ==> !core::is_close::<RaftPlusP>(#[trigger] el[k]) {
            assert forall|k: int| i <= k < j - 1 implies !core::is_close::<RaftP>(#[trigger] log[k]) by {
                assert(el[k] == embed_entry(log[k]));
            }
        }
        if forall|k: int| i <= k < j - 1 ==> !core::is_close::<RaftP>(#[trigger] log[k]) {
            assert forall|k: int| i <= k < j - 1 implies !core::is_close::<RaftPlusP>(#[trigger] el[k]) by {
                assert(el[k] == embed_entry(log[k]));
            }
        }
    }
}

/// A closed raft-rs segment, embedded, is the same action.
pub proof fn lemma_embed_segment(s0: LState, log: Seq<Entry<RaftP>>, i: int, j: int, c: LConstants)
    requires core::adjacent_boundaries::<RaftP>(log, i, j),
    ensures core::segment_refines_from::<RaftPlusP>(s0, embed_log(log), i, j, c)
        == core::segment_refines_from::<RaftP>(s0, log, i, j, c),
{
    lemma_embed_take(log, i);
    lemma_embed_take(log, j);
    lemma_embed_replay(s0, log.take(i));
    lemma_embed_replay(s0, log.take(j));
    lemma_embed_sends(log, i, j);
}

/// A certified raft-rs log, embedded, is certified, and replays to the same state.
pub proof fn lemma_embed_log_inv(s0: LState, log: Seq<Entry<RaftP>>, c: LConstants)
    requires core::log_inv_from::<RaftP>(s0, log, c),
    ensures
        core::log_inv_from::<RaftPlusP>(s0, embed_log(log), c),
        core::replay_from::<RaftPlusP>(s0, embed_log(log)) == core::replay_from::<RaftP>(s0, log),
        core::fully_closed::<RaftP>(log) ==> core::fully_closed::<RaftPlusP>(embed_log(log)),
{
    lemma_embed_replay(s0, log);
    lemma_embed_last_boundary(log);
    core::lemma_last_boundary_is_boundary::<RaftP>(log);
    let b = core::last_boundary::<RaftP>(log);
    let cl = log.take(b);
    lemma_embed_take(log, b);
    reveal(core::refines_from);
    assert forall|i: int, j: int| #![trigger core::adjacent_boundaries::<RaftPlusP>(embed_log(cl), i, j)] core::adjacent_boundaries::<RaftPlusP>(embed_log(cl), i, j)
        implies core::segment_refines_from::<RaftPlusP>(s0, embed_log(cl), i, j, c) by {
        lemma_embed_adjacent(cl, i, j);
        lemma_embed_segment(s0, cl, i, j, c);
    }
}

} // verus!
