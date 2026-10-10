//! [O9] The simulation relation between a raft-rs distributed state and its RaftOR lift, and the lift of the initial
//! state.
//!
//! The relation keeps every raft-rs field (`lifted`, the same constants with `conf_eager = false`, the lifted network)
//! and states what the lift's history variables satisfy:
//! - `node_inv`: the commit index is non-negative, the durable prefix lies in the log, the known-committed entry is the
//!   initialization entry (at commit), a candidate has accepted nothing, a leader its whole log;
//! - the heartbeat bound (S6): raft-rs's leader sends a heartbeat's commit at most the follower's acknowledged match
//!   (`heartbeat_commit_ok`), RaftOR's follower commits at most its accepted prefix; so every acknowledged match
//!   (`match_inv` at the leader, `ack_inv` in the network) and every heartbeat's commit in flight (`hb_inv`) lies
//!   within the follower's `claim` (its accepted prefix or its commit index), while the follower is at that term; a
//!   response's term is at most its sender's (`resp_term_inv`).
//! - `clean`: no AppendEntries, AppendResponse or Snapshot is addressed to its sender (RaftOR's one tightening, T1: a
//!   leader never addresses itself; `step::clean_step` is the hypothesis on the raft-rs behavior, and `clean` follows).
use vstd::prelude::*;
use crate::protocol::Raft::types as R;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::RaftOR::types as O;
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::subsumption::map::*;

verus! {

pub open spec fn lift_net(net: Set<R::LRaftPacket>) -> Set<O::LRaftPacket> {
    net.map(|p: R::LRaftPacket| lift_pkt(p))
}

/// The positions a follower vouches for to its leader: its accepted prefix, or its commit index.
pub open spec fn claim(S: O::LState) -> int {
    if S.accepted >= S.commit_index { S.accepted } else { S.commit_index }
}

/// [T1] No append, reply or snapshot is addressed to its sender.
pub open spec fn clean(ds: RS::RaftDistributedState) -> bool {
    forall|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && (p.msg is AppendEntries || p.msg is AppendResponse || p.msg is Snapshot) ==> p.src != p.dst
}

pub open spec fn node_inv(s: R::LState, S: O::LState) -> bool {
    &&& 0 <= s.commit_index
    &&& 0 <= S.durable_len <= S.log.len()
    &&& S.conf_committed == 0
    &&& s.role is Candidate ==> S.accepted == 0
    &&& s.role is Leader ==> S.accepted == S.log.len()
}

/// A leader's recorded match for `f` (above 0) is within `f`'s claim while `f` is at the leader's term, where it is a
/// follower; or `f` has moved on.
pub open spec fn match_inv(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState) -> bool {
    forall|l: int, f: int| #![trigger ds.server_states[l].match_index[f as u64], ds.server_states[f]]
        0 <= l < ds.num_servers && 0 <= f < ds.num_servers && ds.server_states[l].role is Leader
        && ds.server_states[l].match_index.contains_key(f as u64) && ds.server_states[l].match_index[f as u64] > 0 ==> {
            let t = ds.server_states[l].current_term;
            &&& ds.server_states[f].current_term >= t
            &&& ds.server_states[f].current_term == t ==> ds.server_states[f].role is Follower
                    && ds.server_states[l].match_index[f as u64] as int <= claim(DS.server_states[f])
        }
}

/// A success reply in flight (above 0) is within its sender's claim while the sender is at the reply's term.
pub open spec fn ack_inv(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState) -> bool {
    forall|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && 0 <= p.src < ds.num_servers ==> match p.msg {
        R::LRaftMessage::AppendResponse { term, success, match_index, .. } => success && match_index > 0 ==> {
            &&& ds.server_states[p.src].current_term >= term
            &&& ds.server_states[p.src].current_term == term ==> ds.server_states[p.src].role is Follower
                    && match_index <= claim(DS.server_states[p.src])
        },
        _ => true,
    }
}

/// A heartbeat's commit in flight (above 0) is within its receiver's claim while the receiver is at its term.
pub open spec fn hb_inv(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState) -> bool {
    forall|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && 0 <= p.dst < ds.num_servers ==> match p.msg {
        R::LRaftMessage::AppendEntries { term, prev_index, has_entry, leader_commit, .. } => !has_entry && prev_index == 0 && leader_commit > 0 ==> {
            &&& ds.server_states[p.dst].current_term >= term
            &&& ds.server_states[p.dst].current_term == term ==> ds.server_states[p.dst].role is Follower
                    && leader_commit <= claim(DS.server_states[p.dst])
        },
        _ => true,
    }
}

/// A reply's term is at most its sender's current term.
pub open spec fn resp_term_inv(ds: RS::RaftDistributedState) -> bool {
    forall|p: R::LRaftPacket| #[trigger] ds.network.contains(p) && 0 <= p.src < ds.num_servers ==> match p.msg {
        R::LRaftMessage::AppendResponse { term, .. } => term <= ds.server_states[p.src].current_term,
        _ => true,
    }
}

pub open spec fn sim(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState) -> bool {
    &&& DS.num_servers == ds.num_servers
    &&& ds.server_states.len() == ds.num_servers && ds.server_constants.len() == ds.num_servers
    &&& DS.server_states.len() == ds.num_servers && DS.server_constants.len() == ds.num_servers
    &&& forall|i: int| #![trigger ds.server_states[i]] #![trigger DS.server_states[i]] 0 <= i < ds.num_servers ==>
            lifted(DS.server_states[i], ds.server_states[i]) && node_inv(ds.server_states[i], DS.server_states[i])
    &&& forall|i: int| #![trigger ds.server_constants[i]] #![trigger DS.server_constants[i]] 0 <= i < ds.num_servers ==>
            DS.server_constants[i] == lift_c(ds.server_constants[i])
    &&& DS.network == lift_net(ds.network)
    &&& match_inv(ds, DS)
    &&& ack_inv(ds, DS)
    &&& hb_inv(ds, DS)
    &&& resp_term_inv(ds)
}

pub open spec fn aux_zero() -> Aux {
    Aux { accepted: 0int, durable_len: 0int, sent_len: 0int, conf_committed: 0int }
}

/// The lift of the initial state: every node lifted with the history variables at 0, the records empty.
pub open spec fn lift_init(ds: RS::RaftDistributedState) -> OS::RaftDistributedState {
    OS::RaftDistributedState {
        server_states: Seq::new(ds.num_servers as nat, |i: int| lift_state(ds.server_states[i], aux_zero())),
        server_constants: Seq::new(ds.num_servers as nat, |i: int| lift_c(ds.server_constants[i])),
        network: Set::<O::LRaftPacket>::empty(),
        num_servers: ds.num_servers,
        term_log: Map::<int, Seq<O::LLogEntry>>::empty(),
        term_leader: Map::<int, int>::empty(),
        term_voters: Map::<int, Set<int>>::empty(),
        term_commit: Map::<int, int>::empty(),
        term_commit_quorum: Map::<int, Set<int>>::empty(),
        term_vouched: Map::<int, int>::empty(),
        vote_log: Map::<(int, int), Seq<O::LLogEntry>>::empty(),
        pre_election_votes: Set::<(int, int)>::empty(),
        commit_log: Seq::<O::LLogEntry>::empty(),
        read_snaps: Map::<(int, int), int>::empty(),
        read_blocker: Map::<(int, int), int>::empty(),
        ready_reads: Set::<OS::LReadyRead>::empty(),
        term_config: Map::<int, Set<int>>::empty(),
        term_conf_index: Map::<int, int>::empty(),
        term_commit_config: Map::<int, Set<int>>::empty(),
        term_commit_conf_index: Map::<int, int>::empty(),
        term_outgoing: Map::<int, Set<int>>::empty(),
        term_commit_outgoing: Map::<int, Set<int>>::empty(),
        conf_certs: Map::<int, OS::LConfCert>::empty(),
        term_conf_certs: Map::<(int, int), OS::LConfCert>::empty(),
        term_commit_log: Map::<int, Seq<O::LLogEntry>>::empty(),
        term_barrier: Map::<int, OS::LConfCert>::empty(),
        term_barrier_log: Map::<int, Seq<O::LLogEntry>>::empty(),
    }
}

pub proof fn lemma_lift_net_empty()
    ensures lift_net(Set::<R::LRaftPacket>::empty()) == Set::<O::LRaftPacket>::empty(),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert(lift_net(Set::<R::LRaftPacket>::empty()) =~= Set::<O::LRaftPacket>::empty());
}

/// Membership in the lifted network.
pub proof fn lemma_lift_net_contains(net: Set<R::LRaftPacket>, p: R::LRaftPacket)
    ensures net.contains(p) ==> lift_net(net).contains(lift_pkt(p)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
}

pub proof fn lemma_lift_net_member(net: Set<R::LRaftPacket>, P: O::LRaftPacket)
    requires lift_net(net).contains(P),
    ensures exists|p: R::LRaftPacket| #[trigger] net.contains(p) && lift_pkt(p) == P,
{
    broadcast use vstd::set::Set::lemma_map_contains;
}

/// The lifted constants are well formed when the raft-rs ones are.
pub proof fn lemma_wf_lift(ds: RS::RaftDistributedState, DS: OS::RaftDistributedState)
    requires RS::WellFormedRaftDistributed(ds), sim(ds, DS),
    ensures OS::WellFormedRaftDistributed(DS),
{
    assert forall|i: int| #![trigger DS.server_constants[i]] 0 <= i < DS.num_servers implies {
        &&& DS.server_constants[i].my_id == i
        &&& DS.server_constants[i].servers =~= Set::<int>::range(0, DS.num_servers)
        &&& DS.server_constants[i].init_config == DS.server_constants[0].init_config
        &&& DS.server_constants[i].init_config.subset_of(Set::<int>::range(0, DS.num_servers))
        &&& DS.server_constants[i].init_config.len() > 0
        &&& DS.server_constants[i].conf_eager == DS.server_constants[0].conf_eager
    } by {
        assert(ds.server_constants[i].my_id == i);
        assert(DS.server_constants[0] == lift_c(ds.server_constants[0]));
    }
}

/// The initial state lifts to RaftOR's initial state, in the relation.
pub proof fn lemma_init_lift(ds: RS::RaftDistributedState)
    requires RS::RaftDistributedInit(ds), clean(ds),
    ensures OS::RaftDistributedInit(lift_init(ds)), sim(ds, lift_init(ds)),
{
    let DS = lift_init(ds);
    lemma_lift_net_empty();
    assert forall|i: int| #![trigger ds.server_states[i]] #![trigger DS.server_states[i]] 0 <= i < ds.num_servers implies
        lifted(DS.server_states[i], ds.server_states[i]) && node_inv(ds.server_states[i], DS.server_states[i]) by {
        let s = ds.server_states[i];
        assert(crate::protocol::Raft::raft::LInit(s, ds.server_constants[i]));
        lemma_lift_log_empty();
        lemma_lift_reads_empty();
        assert(crate::protocol::RaftOR::raft::LInit(DS.server_states[i], DS.server_constants[i]));
    }
    assert forall|i: int| #![trigger ds.server_constants[i]] #![trigger DS.server_constants[i]] 0 <= i < ds.num_servers implies DS.server_constants[i] == lift_c(ds.server_constants[i]) by {}
    lemma_wf_lift(ds, DS);
    assert forall|i: int| #![trigger DS.server_states[i]] #![trigger DS.server_constants[i]] 0 <= i < DS.num_servers implies crate::protocol::RaftOR::raft::LInit(DS.server_states[i], DS.server_constants[i]) by {
        assert(crate::protocol::Raft::raft::LInit(ds.server_states[i], ds.server_constants[i]));
        lemma_lift_log_empty();
        lemma_lift_reads_empty();
    }
}

} // verus!
