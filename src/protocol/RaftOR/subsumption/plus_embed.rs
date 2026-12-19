//! [B45, M3] raft-rs without crashes is Raft⁺ with every log durable at every state.
//!
//! A raft-rs behavior (`refinement_proof/state_machine.rs`) is a Raft⁺ run whose durable lengths are the log lengths
//! (`embed_state`): each step is an `Act` step of its kind, after no flush and followed by a flush to the new log. Raft⁺'s
//! guards hold there (a campaign's log is durable; a leader counts itself at its whole log, raft-rs's own rule), and
//! the durable rules stay within the new log. So Raft⁺ excludes no crash-free raft-rs behavior, and
//! `theorem_subsumption_safety` follows from `theorem_subsumption_plus_safety` (`theorem_subsumption_from_plus`).
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::raft as RA;
use crate::protocol::Raft::raft_refinement::LNextAtomic;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::Raft::refinement_proof::step_kinds as SK;
use crate::protocol::Raft::refinement_proof::invariants as RI;
use crate::protocol::Raft::refinement_proof::induction as RInd;
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::refinement_proof::invariants as OI;
use crate::protocol::RaftOR::subsumption::sim::*;
use crate::protocol::RaftOR::subsumption::step::clean_step;
use crate::protocol::RaftOR::subsumption::behavior::clean_behavior;
use crate::protocol::RaftOR::subsumption::plus::*;
use crate::protocol::RaftOR::subsumption::plus_step::*;

verus! {

/// A crash-free raft-rs state as a Raft⁺ state: every log durable.
pub open spec fn embed_state(ds: RS::RaftDistributedState) -> PlusState {
    PlusState { ds, durable: Seq::new(ds.num_servers as nat, |j: int| ds.server_states[j].log.len() as int) }
}

/// A raft-rs step's witnesses: its kind, and the action record they satisfy (`extract_step` keeps only the kind).
pub proof fn lemma_extract_step_t(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState) -> (st: SK::Step)
    requires RS::RaftDistributedNext(ds, ds_),
    ensures
        SK::step_ok(ds, ds_, st),
        RS::RaftActionProducesT(ds, st.server_id, ds.server_states[st.server_id], ds_.server_states[st.server_id],
            ds.server_constants[st.server_id], st.sent, st.received_from, st.target),
{
    let server_id = choose|sid: int| #![trigger ds.server_states[sid]] {
        &&& 0 <= sid < ds.num_servers
        &&& (forall|j: int| #![trigger ds_.server_states[j]] 0 <= j < ds.num_servers && j != sid ==> ds_.server_states[j] == ds.server_states[j])
        &&& RS::RaftServerStepWithNetwork(ds, ds_, sid)
    };
    let s = ds.server_states[server_id];
    let s_ = ds_.server_states[server_id];
    let c = ds.server_constants[server_id];
    let (sent, received_from, target) = choose|sp: Seq<R::LRaftMessage>, rf: Option<int>, tg: Option<int>|
        #![trigger RS::RaftActionProducesT(ds, server_id, s, s_, c, sp, rf, tg)]
        {
            &&& RS::RaftActionProducesT(ds, server_id, s, s_, c, sp, rf, tg)
            &&& (forall|pkt: R::LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
            &&& (forall|pkt: R::LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                    &&& pkt.src == server_id
                    &&& 0 <= pkt.dst < ds.num_servers
                    &&& (exists|i: int| 0 <= i < sp.len() && pkt.msg == sp[i])
                    &&& RS::routed_msg(rf, tg, pkt)
                })
            &&& RS::ghost_step(ds, ds_, server_id, s, s_, c, sp)
        };
    let kind = SK::classify_step(ds, server_id, s, s_, c, sent, received_from, target);
    RS::lemma_action_produces_t_implies_atomic(ds, server_id, s, s_, c, sent, received_from, target);
    let st = SK::Step { server_id, sent, received_from, target, kind };
    assert(SK::kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
    assert(RS::ghost_step(ds, ds_, st.server_id, s, s_, c, st.sent));
    assert(LNextAtomic(s, s_, c));
    assert(SK::step_ok(ds, ds_, st));
    st
}

/// At durable length = log length, Raft⁺'s guards are raft-rs's.
pub proof fn lemma_kind_guard_full(k: SK::StepKind, ds: RS::RaftDistributedState, i: int, s: R::LState, s_: R::LState, c: R::LConstants, sp: Seq<R::LRaftMessage>)
    requires SK::kind_holds(k, ds, i, s, s_, c, sp),
    ensures plus_guard(k, s, c, s.log.len() as int),
{
    if let SK::StepKind::AdvanceCommit { nci } = k {
        assert(RA::LAdvanceCommitIndex(s, s_, c, nci, sp));
        assert(replicator_set_plus(s, c, nci, s.log.len() as int) =~= RA::replicator_set(s, c, nci));
    }
}

/// At durable length = log length, a kind's durable rule stays within the new log: only an accept and an install
/// change the log other than by growing it, and their rules give the new log's length or less.
pub proof fn lemma_kind_rule_full(k: SK::StepKind, ds: RS::RaftDistributedState, i: int, s: R::LState, s_: R::LState, c: R::LConstants, sp: Seq<R::LRaftMessage>)
    requires SK::kind_holds(k, ds, i, s, s_, c, sp), s.commit_index <= s.log.len(),
    ensures durable_after(k, s, s_, s.log.len() as int) <= s_.log.len(),
{
    match k {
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
            lemma_kind_log_kept(k, ds, i, s, s_, c, sp);
        },
    }
}

/// Every other kind keeps the log or grows it.
pub proof fn lemma_kind_log_kept(k: SK::StepKind, ds: RS::RaftDistributedState, i: int, s: R::LState, s_: R::LState, c: R::LConstants, sp: Seq<R::LRaftMessage>)
    requires SK::kind_holds(k, ds, i, s, s_, c, sp), !(k is FollowerAppend), !(k is StaleAppend), !(k is InstallSnapshot),
    ensures s.log.len() <= s_.log.len(),
{
    match k {
        SK::StepKind::StepDown { new_term, .. } => { assert(RA::LStepDown(s, s_, c, new_term, sp)); },
        SK::StepKind::FollowerHeartbeat { term, leader_commit, read_ctx, .. } => {
            assert(RA::LFollowerHeartbeat(s, s_, c, term, leader_commit, read_ctx, sp));
        },
        SK::StepKind::RejectAppend { term, prev, prev_term, has_entry, .. } => {
            assert(RA::LRejectAppendEntries(s, s_, c, term, prev, prev_term, has_entry, sp));
        },
        _ => {},
    }
}

/// A raft-rs step under raft-rs's invariant is an `Act` step between the embedded states.
pub proof fn lemma_embed_step(ds: RS::RaftDistributedState, ds_: RS::RaftDistributedState) -> (step: PlusStep)
    requires RS::RaftDistributedNext(ds, ds_), clean_step(ds, ds_), RI::RaftSafetyInvariant(ds),
    ensures
        plus_step_ok(embed_state(ds), embed_state(ds_), step),
        step matches PlusStep::Act { st, .. } && st.target != Some(st.server_id),
{
    let st = lemma_extract_step_t(ds, ds_);
    let i = st.server_id;
    let (s, s_, c) = (ds.server_states[i], ds_.server_states[i], ds.server_constants[i]);
    assert(SK::kind_holds(st.kind, ds, i, s, s_, c, st.sent));
    assert(RI::CommitIndexBounded(ds));
    assert(s.commit_index <= s.log.len());
    lemma_kind_guard_full(st.kind, ds, i, s, s_, c, st.sent);
    lemma_kind_rule_full(st.kind, ds, i, s, s_, c, st.sent);
    assert(st.target != Some(i)) by {
        if st.target == Some(i) {
            assert(!RS::RaftActionProducesT(ds, i, ds.server_states[i], ds_.server_states[i], ds.server_constants[i], st.sent, st.received_from, Some(i)));
        }
    }
    let (p, p_) = (embed_state(ds), embed_state(ds_));
    assert(RS::WellFormedRaftDistributed(ds_));
    assert(p_.durable =~= p.durable.update(i, s_.log.len() as int)) by {
        assert forall|j: int| 0 <= j < p_.durable.len() implies #[trigger] p_.durable[j] == p.durable.update(i, s_.log.len() as int)[j] by {
            if j != i { assert(ds_.server_states[j] == ds.server_states[j]); }
        }
    }
    let step = PlusStep::Act { st, pre: s.log.len() as int, post: s_.log.len() as int };
    assert(act_ok(p, p_, st, s.log.len() as int, s_.log.len() as int));
    step
}

/// The steps of the embedded prefix `b[0..=k]`.
pub proof fn lemma_embed_prefix(b: RS::RaftBehavior, k: int) -> (steps: Seq<PlusStep>)
    requires RS::IsValidRaftBehavior(b), clean_behavior(b), 0 <= k < b.len(),
    ensures
        steps.len() == k,
        forall|j: int| #![trigger steps[j]] 0 <= j < k ==> plus_step_ok(embed_state(b[j]), embed_state(b[j + 1]), steps[j])
            && (steps[j] matches PlusStep::Act { st, .. } && st.target != Some(st.server_id)),
    decreases k,
{
    hide(plus_step_ok);
    hide(RI::RaftSafetyInvariant);
    hide(RS::RaftDistributedNext);
    hide(clean_step);
    if k == 0 {
        Seq::<PlusStep>::empty()
    } else {
        let steps0 = lemma_embed_prefix(b, k - 1);
        RInd::lemma_invariant_holds_throughout_behavior(b, k - 1);
        assert(RS::RaftDistributedNext(b[k - 1], b[k]));
        assert(clean_step(b[k - 1], b[k]));
        let step = lemma_embed_step(b[k - 1], b[k]);
        let steps = steps0.push(step);
        assert forall|j: int| #![trigger steps[j]] 0 <= j < k implies plus_step_ok(embed_state(b[j]), embed_state(b[j + 1]), steps[j])
            && (steps[j] matches PlusStep::Act { st, .. } && st.target != Some(st.server_id)) by {
            if j < k - 1 { assert(steps[j] == steps0[j]); } else { assert(steps[j] == step); }
        }
        steps
    }
}

/// [O9 through B45] `theorem_subsumption_safety` again, from the Raft⁺ theorem: RaftOR's safety invariant holds at a lift
/// of every state of a clean raft-rs behavior.
pub proof fn theorem_subsumption_from_plus(b: RS::RaftBehavior, k: int) -> (DS: OS::RaftDistributedState)
    requires RS::IsValidRaftBehavior(b), clean_behavior(b), 0 <= k < b.len(),
    ensures sim(b[k], DS), OI::RaftSafetyInvariant(DS),
{
    let steps = lemma_embed_prefix(b, k);
    let pb = Seq::new((k + 1) as nat, |j: int| embed_state(b[j]));
    assert(plus_init(pb[0])) by {
        assert(RS::RaftDistributedInit(b[0]));
        assert(pb[0].durable =~= Seq::new(b[0].num_servers as nat, |j: int| 0int)) by {
            assert forall|j: int| 0 <= j < b[0].num_servers implies #[trigger] pb[0].durable[j] == 0 by {
                assert(crate::protocol::Raft::raft::LInit(b[0].server_states[j], b[0].server_constants[j]));
            }
        }
    }
    assert forall|j: int| #![trigger steps[j]] 0 <= j < steps.len() implies plus_step_ok(pb[j], pb[j + 1], steps[j]) by {
        assert(pb[j] == embed_state(b[j]) && pb[j + 1] == embed_state(b[j + 1]));
    }
    assert(plus_run(pb, steps));
    assert(plus_clean(steps)) by {
        assert forall|j: int| #![trigger steps[j]] 0 <= j < steps.len() implies match steps[j] {
            PlusStep::Act { st, .. } => st.target != Some(st.server_id),
            _ => true,
        } by {}
    }
    let DS = theorem_subsumption_plus_safety(pb, steps, k);
    assert(pb[k] == embed_state(b[k]));
    DS
}

} // verus!
