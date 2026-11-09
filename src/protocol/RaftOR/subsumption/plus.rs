//! [B45, M2b] Raft⁺: raft-rs's distributed model with crashes and early sends (docs/ghost-log/raftrs/b45.md §3a).
//!
//! raft-rs's distributed model (`refinement_proof/state_machine.rs`) has no crash, and its leader counts itself in
//! every commit quorum at its whole log: its log is durable with every change. Under B45 a leader sends entries before
//! it has persisted them, counts itself only up to what it has persisted, and a crash loses the rest. Raft⁺ adds what
//! that needs and nothing else:
//! - **State:** raft-rs's distributed state, and a durable length per server.
//! - **Steps** (`PlusStep`), annotated so that the lift (M3) needs no choice:
//!   - `Act`: one raft-rs step (`step_ok`, `RaftActionProducesT`) with its kind, after a flush to `pre` and followed by
//!     one to `post`. The durable length follows RaftOR's rule for the action the step lifts to (`durable_after`): a
//!     follower's accept makes its new log durable, a reply makes the position it names durable, a cut of the log cuts
//!     the durable prefix. The composition (M5) takes the flushes from the Persisted marks.
//!   - `Flush`: the durable length of one server rises, nothing else changes.
//!   - `Restart`: `LRestartRS` at the durable length `pre` (the log cut there, the saved commit and applied index,
//!     term and vote kept, role Follower, volatile state forgotten). The network keeps every packet.
//! - **Guards narrowed against raft-rs** (`plus_guard`), RaftOR's:
//!   - a Timeout asks for a durable log (raft-rs's vote requests are persisted messages: they leave only after the
//!     campaign's Ready is persisted, so a crash before that is cut before the campaign);
//!   - a leader counts itself in a commit quorum only up to its durable length (raft-rs: the leader's own `matched` is
//!     its persisted index).
//! - **A follower restarts with its whole log and its commit index.** Its outputs are persisted messages, so its last
//!   Ready whose outputs left is at or before its last persisted Ready; the cut is there, where the store holds the log
//!   and the hard state (commit included) the node had. Only a leader's cut can lie beyond its persisted Ready.
//!
//! The ghost history fields of raft-rs's distributed state play no part here (the safety of Raft⁺ comes from RaftOR
//! through the lift); a restart leaves them as they are.
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::Raft::refinement_proof::step_kinds as SK;
use crate::protocol::Raft::crash::LRestartRS;

verus! {

/// raft-rs's distributed state, and each server's durable length.
pub struct PlusState {
    pub ds: RS::RaftDistributedState,
    pub durable: Seq<int>,
}

/// [S8-2] The durable length after a reply that names `pos` (RaftOR's `durable_covering`).
pub open spec fn covering(d: int, pos: int) -> int {
    if d >= pos { d } else { pos }
}

/// [S8] The durable length after a raft-rs step of kind `k` from durable length `d`: RaftOR's rule for the action the
/// step lifts to (`subsumption::follower`'s `aux_follower_append`, `aux_stale`, `aux_install`; every other action
/// keeps it).
pub open spec fn durable_after(k: SK::StepKind, s: R::LState, s_: R::LState, d: int) -> int {
    match k {
        SK::StepKind::FollowerAppend { .. } => s_.log.len() as int,
        SK::StepKind::StaleAppend { .. } => covering(d, s.commit_index),
        SK::StepKind::InstallSnapshot { index, .. } =>
            if s_ == s { covering(d, s.commit_index) } else if s_.log == s.log { covering(d, index) } else { index },
        _ => d,
    }
}

/// [S8] The servers that have the log up to `idx`, among the voters: the leader only up to its durable length `d`
/// (RaftOR's `replicator_set`).
pub open spec fn replicator_set_plus(s: R::LState, c: R::LConstants, idx: int, d: int) -> Set<int> {
    RA::voters_of(s).filter(|v: int|
        (v == c.my_id && idx <= d)
        || (s.match_index.contains_key(v as u64) && s.match_index[v as u64] as int >= idx)
    )
}

/// The guards Raft⁺ adds to raft-rs's, at durable length `d`.
pub open spec fn plus_guard(k: SK::StepKind, s: R::LState, c: R::LConstants, d: int) -> bool {
    match k {
        SK::StepKind::Timeout => d == s.log.len(),
        SK::StepKind::AdvanceCommit { nci } => RA::quorum_ok(replicator_set_plus(s, c, nci, d), s.config, s.outgoing),
        _ => true,
    }
}

/// One step of Raft⁺, with what the lift needs to know.
pub enum PlusStep {
    /// A raft-rs step, after a flush of the stepping server to `pre` and followed by one to `post`.
    Act { st: SK::Step, pre: int, post: int },
    /// Server `i`'s durable length rises to `len`.
    Flush { i: int, len: int },
    /// Server `i` crashes with durable length `pre` and restarts.
    Restart { i: int, pre: int, new_commit: int, new_applied: int },
}

/// The durable lengths: one per server, each within its log.
pub open spec fn durable_inv(p: PlusState) -> bool {
    &&& p.durable.len() == p.ds.num_servers
    &&& p.ds.server_states.len() == p.ds.num_servers
    &&& forall|j: int| #![trigger p.durable[j]] 0 <= j < p.ds.num_servers ==>
            0 <= p.durable[j] <= p.ds.server_states[j].log.len()
}

pub open spec fn act_ok(p: PlusState, p_: PlusState, st: SK::Step, pre: int, post: int) -> bool {
    let i = st.server_id;
    let s = p.ds.server_states[i];
    let s_ = p_.ds.server_states[i];
    let c = p.ds.server_constants[i];
    &&& RS::WellFormedRaftDistributed(p.ds)
    &&& RS::WellFormedRaftDistributed(p_.ds)
    &&& p_.ds.num_servers == p.ds.num_servers
    &&& p_.ds.server_constants == p.ds.server_constants
    &&& SK::step_ok(p.ds, p_.ds, st)
    &&& RS::RaftActionProducesT(p.ds, i, s, s_, c, st.sent, st.received_from, st.target)
    &&& p.durable.len() == p.ds.num_servers
    &&& p.durable[i] <= pre <= s.log.len()
    &&& plus_guard(st.kind, s, c, pre)
    &&& durable_after(st.kind, s, s_, pre) <= post <= s_.log.len()
    &&& p_.durable == p.durable.update(i, post)
}

pub open spec fn flush_ok(p: PlusState, p_: PlusState, i: int, len: int) -> bool {
    &&& RS::WellFormedRaftDistributed(p.ds)
    &&& 0 <= i < p.ds.num_servers
    &&& p.durable.len() == p.ds.num_servers
    &&& p.durable[i] < len <= p.ds.server_states[i].log.len()
    &&& p_.ds == p.ds
    &&& p_.durable == p.durable.update(i, len)
}

pub open spec fn restart_ok(p: PlusState, p_: PlusState, i: int, pre: int, new_commit: int, new_applied: int) -> bool {
    let s = p.ds.server_states[i];
    let c = p.ds.server_constants[i];
    &&& RS::WellFormedRaftDistributed(p.ds)
    &&& 0 <= i < p.ds.num_servers
    &&& p.durable.len() == p.ds.num_servers
    &&& p.durable[i] <= pre <= s.log.len()
    // a follower's cut is its last persisted Ready: the store holds its log and its commit index
    &&& s.role is Follower ==> pre == s.log.len() && new_commit == s.commit_index
    &&& LRestartRS(s, p_.ds.server_states[i], c, pre, new_commit, new_applied, Seq::<R::LRaftMessage>::empty())
    &&& p_.ds == (RS::RaftDistributedState { server_states: p.ds.server_states.update(i, p_.ds.server_states[i]), ..p.ds })
    &&& p_.durable == p.durable.update(i, pre)
}

pub open spec fn plus_step_ok(p: PlusState, p_: PlusState, step: PlusStep) -> bool {
    match step {
        PlusStep::Act { st, pre, post } => act_ok(p, p_, st, pre, post),
        PlusStep::Flush { i, len } => flush_ok(p, p_, i, len),
        PlusStep::Restart { i, pre, new_commit, new_applied } => restart_ok(p, p_, i, pre, new_commit, new_applied),
    }
}

/// The initial state: raft-rs's, with nothing durable (every log is empty).
pub open spec fn plus_init(p: PlusState) -> bool {
    &&& RS::RaftDistributedInit(p.ds)
    &&& p.durable == Seq::new(p.ds.num_servers as nat, |j: int| 0int)
}

/// A run of Raft⁺: the states and the steps between them.
pub open spec fn plus_run(b: Seq<PlusState>, steps: Seq<PlusStep>) -> bool {
    &&& b.len() >= 1
    &&& steps.len() == b.len() - 1
    &&& plus_init(b[0])
    &&& forall|k: int| #![trigger steps[k]] 0 <= k < steps.len() ==> plus_step_ok(b[k], b[k + 1], steps[k])
}

/// [T1] No step addresses a message to its own node.
pub open spec fn plus_clean(steps: Seq<PlusStep>) -> bool {
    forall|k: int| #![trigger steps[k]] 0 <= k < steps.len() ==> match steps[k] {
        PlusStep::Act { st, .. } => st.target != Some(st.server_id),
        _ => true,
    }
}

// ---------------------------------------------------------------
// Basic facts
// ---------------------------------------------------------------

/// A raft-rs step of Raft⁺ is a step of raft-rs's distributed model.
pub proof fn lemma_act_raft_next(p: PlusState, p_: PlusState, st: SK::Step, pre: int, post: int)
    requires act_ok(p, p_, st, pre, post),
    ensures RS::RaftDistributedNext(p.ds, p_.ds),
{
    let (ds, ds_) = (p.ds, p_.ds);
    let i = st.server_id;
    let s = ds.server_states[i];
    let s_ = ds_.server_states[i];
    let c = ds.server_constants[i];
    assert(RS::RaftServerStepWithNetwork(ds, ds_, i)) by {
        assert(RS::RaftActionProducesT(ds, i, s, s_, c, st.sent, st.received_from, st.target));
        assert(RS::ghost_step(ds, ds_, i, s, s_, c, st.sent));
    }
    assert(0 <= i < ds.num_servers);
}

/// The initial state keeps `durable_inv`.
pub proof fn lemma_plus_init_inv(p: PlusState)
    requires plus_init(p),
    ensures durable_inv(p),
{
    assert forall|j: int| #![trigger p.durable[j]] 0 <= j < p.ds.num_servers implies
        0 <= p.durable[j] <= p.ds.server_states[j].log.len() by {
        assert(crate::protocol::Raft::raft::LInit(p.ds.server_states[j], p.ds.server_constants[j]));
    }
}

/// Every step keeps `durable_inv`.
pub proof fn lemma_plus_step_inv(p: PlusState, p_: PlusState, step: PlusStep)
    requires durable_inv(p), plus_step_ok(p, p_, step),
    ensures durable_inv(p_),
{
    match step {
        PlusStep::Act { st, pre, post } => {
            let i = st.server_id;
            let s = p.ds.server_states[i];
            let s_ = p_.ds.server_states[i];
            assert(0 <= i < p.ds.num_servers);
            assert(p_.ds.server_states.len() == p_.ds.num_servers);
            assert(0 <= p.durable[i]);
            assert(0 <= post) by {
                if st.kind is InstallSnapshot {
                    let index = st.kind->InstallSnapshot_index;
                    assert(RA::LInstallSnapshot(s, s_, p.ds.server_constants[i], st.kind->InstallSnapshot_term, index,
                        st.kind->InstallSnapshot_snap_term, st.kind->InstallSnapshot_prefix, st.sent));
                }
            }
            assert forall|j: int| #![trigger p_.durable[j]] 0 <= j < p_.ds.num_servers implies
                0 <= p_.durable[j] <= p_.ds.server_states[j].log.len() by {
                if j != i {
                    assert(p_.ds.server_states[j] == p.ds.server_states[j]);
                    assert(p_.durable[j] == p.durable[j]);
                }
            }
        },
        PlusStep::Flush { i, len } => {
            assert forall|j: int| #![trigger p_.durable[j]] 0 <= j < p_.ds.num_servers implies
                0 <= p_.durable[j] <= p_.ds.server_states[j].log.len() by {
                if j != i { assert(p_.durable[j] == p.durable[j]); }
                else { assert(0 <= p.durable[i]); }
            }
        },
        PlusStep::Restart { i, pre, new_commit, new_applied } => {
            let s = p.ds.server_states[i];
            let s_ = p_.ds.server_states[i];
            assert(LRestartRS(s, s_, p.ds.server_constants[i], pre, new_commit, new_applied, Seq::<R::LRaftMessage>::empty()));
            assert(s_.log.len() == pre);
            assert(0 <= p.durable[i]);
            assert forall|j: int| #![trigger p_.durable[j]] 0 <= j < p_.ds.num_servers implies
                0 <= p_.durable[j] <= p_.ds.server_states[j].log.len() by {
                if j != i {
                    assert(p_.ds.server_states[j] == p.ds.server_states[j]);
                    assert(p_.durable[j] == p.durable[j]);
                }
            }
        },
    }
}

/// `durable_inv` holds along a run.
pub proof fn lemma_plus_run_inv(b: Seq<PlusState>, steps: Seq<PlusStep>, k: int)
    requires plus_run(b, steps), 0 <= k < b.len(),
    ensures durable_inv(b[k]),
    decreases k,
{
    if k == 0 {
        lemma_plus_init_inv(b[0]);
    } else {
        lemma_plus_run_inv(b, steps, k - 1);
        assert(plus_step_ok(b[k - 1], b[k], steps[k - 1]));
        lemma_plus_step_inv(b[k - 1], b[k], steps[k - 1]);
    }
}

/// A restart keeps the cluster's shape (the constants, the network, the other servers).
pub proof fn lemma_restart_frame(p: PlusState, p_: PlusState, i: int, pre: int, nc: int, na: int)
    requires restart_ok(p, p_, i, pre, nc, na),
    ensures
        RS::WellFormedRaftDistributed(p_.ds),
        p_.ds.network == p.ds.network,
        p_.ds.num_servers == p.ds.num_servers,
        p_.ds.server_constants == p.ds.server_constants,
        p_.ds.server_states.len() == p.ds.server_states.len(),
        forall|j: int| #![trigger p_.ds.server_states[j]] 0 <= j < p.ds.num_servers && j != i ==>
            p_.ds.server_states[j] == p.ds.server_states[j],
{
}

} // verus!
