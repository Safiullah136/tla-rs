//! [port, A3] The ghost-log coupling of the raft-rs port. Port-owned file
//! (audit section 4.0), no raft-rs counterpart.
//!
//! What lives here:
//! - the views: how a wire `Message` reads as the spec's `LRaftMessage`
//!   (pre-audit section 2.1) and how a `Raft` reads as the spec's `LState`
//!   (`state_view`, pre-audit section 1: V1 votes / V2 match / V3 next are
//!   ghost fields of `Raft`, frozen by role);
//! - the handler-boundary invariant `inv`: the ghost log replays to the
//!   state view (`coupled`), the closed prefix refines the spec (`log_inv`),
//!   the log is fully closed and well formed, the ghost constants agree with
//!   the configuration (`c_bound`), the first-submission gate holds
//!   (`gate`), and every message queued for the wire is a copy of a `Send`
//!   in the log (`wire_ok`, emission rule E1);
//! - the ghost-only operations (open_recv / open_tick / ghost_set /
//!   ghost_send / close_seg): instrumentation's own additions next to the
//!   port's statements, never replacing them (the instrumentation
//!   principle of implementation/Raft/ghost_log_exp.rs);
//! - the base case: a fresh node (`RawNode::new_gated`) replays the empty
//!   log to its own view, i.e. LInit.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::ghost_log::{
    Entry as GEntry, ActionLabel, LogField, LogValue, replay, apply_set, init_state, log_inv,
    fully_closed, wf as log_wf, seg_state, seg_sends, seg_trigger, action_holds, label_compatible,
    is_opener, lemma_seg_open, lemma_seg_set, lemma_seg_send, lemma_seg_close, lemma_empty_log_refines,
    routed, seg_dsts_ok, dst_ok, lemma_routed_empty, lemma_routed_push_non_close, lemma_routed_push_close,
    last_boundary, group_trigger, lemma_no_send_entries, lemma_last_boundary_push_non_close,
};
use crate::ports::raftrs::eraftpb::{Message, MessageType};
use crate::ports::raftrs::alpha::{value_view, ents_view};
use crate::ports::raftrs::raft::{Raft, StateRole, INVALID_INDEX};
use crate::ports::raftrs::ProgressState;
use crate::ports::raftrs::storage::Storage;

verus! {

/// Every send of the open segment goes to `d` (the routing ticket a close
/// discharges: a response segment's sends all go back to the group's sender).
pub open spec fn seg_sends_to(log: Seq<GEntry>, d: int) -> bool {
    forall|t: int| last_boundary(log) <= t < log.len() && (#[trigger] log[t]) is Send ==> log[t]->Send_0 == d
}

// ---------------------------------------------------------------
// Message view (pre-audit section 2.1)
// ---------------------------------------------------------------

/// The wire message types the spec models. Everything else is either local
/// (MsgHup / MsgBeat / MsgPropose / MsgUnreachable, never on the wire) or
/// outside the first-submission gate (`gated_msg_type_spec`).
pub open spec fn modeled_msg_type(t: MessageType) -> bool {
    ||| t == MessageType::MsgRequestVote
    ||| t == MessageType::MsgRequestVoteResponse
    ||| t == MessageType::MsgAppend
    ||| t == MessageType::MsgAppendResponse
    ||| t == MessageType::MsgHeartbeat
    ||| t == MessageType::MsgHeartbeatResponse
    // [A7] pre-vote (spec PreVote / PreVoteResponse)
    ||| t == MessageType::MsgRequestPreVote
    ||| t == MessageType::MsgRequestPreVoteResponse
}

/// A wire message as the spec sees it. A heartbeat is an AppendEntries with
/// no entry and prev 0/0 (LFollowerHeartbeat); a heartbeat response is a
/// successful AppendResponse reporting nothing (match 0). An append with an
/// entry carries that entry's own term and value (the spec's payload).
/// The spec's server index of a raft id: its rank in the (static) voter
/// set. The distributed model (refinement_proof/) indexes servers 0..N-1
/// with `my_id == index`; raft-rs ids are arbitrary non-zero u64s, and the
/// rank is the canonical bijection every node computes from the same
/// configuration (A4).
pub open spec fn rank(voters: Set<u64>, id: u64) -> int {
    voters.filter(|x: u64| x < id).len() as int
}

/// The raft id at a server index (the inverse of `rank` on the voters).
pub open spec fn unrank(voters: Set<u64>, i: int) -> u64 {
    choose|x: u64| #[trigger] voters.contains(x) && rank(voters, x) == i
}

/// A set of raft ids as a set of server indices.
pub open spec fn idx_view(voters: Set<u64>, s: Set<u64>) -> Set<int> {
    s.map(|x: u64| rank(voters, x))
}

/// A voter's rank is a valid server index.
pub proof fn lemma_rank_bounds(voters: Set<u64>, id: u64)
    requires voters.contains(id),
    ensures 0 <= rank(voters, id) < voters.len(),
{
    let below = voters.filter(|x: u64| x < id);
    assert(below.subset_of(voters.remove(id)));
    vstd::set_lib::lemma_len_subset(below, voters.remove(id));
    vstd::set::lemma_set_remove_len(voters, id);
}

/// Distinct voters have distinct ranks (the smaller one ranks strictly lower).
pub proof fn lemma_rank_injective(voters: Set<u64>, a: u64, b: u64)
    requires voters.contains(a), voters.contains(b), a != b,
    ensures rank(voters, a) != rank(voters, b),
{
    let (lo, hi) = if a < b { (a, b) } else { (b, a) };
    let ba = voters.filter(|x: u64| x < lo);
    let bb = voters.filter(|x: u64| x < hi);
    assert(ba.insert(lo).subset_of(bb));
    assert(!ba.contains(lo));
    vstd::set::lemma_set_insert_len(ba, lo);
    vstd::set_lib::lemma_len_subset(ba.insert(lo), bb);
}

pub proof fn lemma_unrank_rank(voters: Set<u64>, id: u64)
    requires voters.contains(id),
    ensures unrank(voters, rank(voters, id)) == id,
{
    let x = unrank(voters, rank(voters, id));
    assert(voters.contains(x) && rank(voters, x) == rank(voters, id));
    if x != id { lemma_rank_injective(voters, x, id); }
}

/// The ranks of a subset of the voters keep its cardinality.
pub proof fn lemma_idx_view_len(voters: Set<u64>, s: Set<u64>)
    requires s.subset_of(voters),
    ensures idx_view(voters, s).len() == s.len(),
{
    let f = |x: u64| rank(voters, x);
    assert(s.injective_on(f)) by {
        assert forall|a: u64, b: u64| s.contains(a) && s.contains(b) && f(a) == f(b) implies a == b by {
            if a != b { lemma_rank_injective(voters, a, b); }
        }
    }
    vstd::set_lib::lemma_map_size(s, idx_view(voters, s), f);
}

/// The voters' ranks are exactly the server indices 0..N-1.
pub proof fn lemma_idx_view_range(voters: Set<u64>)
    ensures idx_view(voters, voters) == Set::<int>::range(0, voters.len() as int),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let n = voters.len() as int;
    let img = idx_view(voters, voters);
    let rg = Set::<int>::range(0, n);
    vstd::set_lib::lemma_int_range(0, n);
    assert(img.subset_of(rg)) by {
        assert forall|y: int| img.contains(y) implies rg.contains(y) by {
            let x = choose|x: u64| #[trigger] voters.contains(x) && y == rank(voters, x);
            lemma_rank_bounds(voters, x);
        }
    }
    lemma_idx_view_len(voters, voters);
    assert(rg.len() == n) by { vstd::set_lib::lemma_int_range(0, n); }
    assert(img =~= rg) by {
        if exists|y: int| rg.contains(y) && !img.contains(y) {
            let y = choose|y: int| rg.contains(y) && !img.contains(y);
            vstd::set::lemma_set_insert_len(img, y);
            vstd::set_lib::lemma_len_subset(img.insert(y), rg);
        }
    }
}

pub proof fn lemma_idx_view_contains(voters: Set<u64>, s: Set<u64>, x: u64)
    requires s.contains(x),
    ensures idx_view(voters, s).contains(rank(voters, x)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
}

/// Inserting a voter into a set inserts its rank into the index view.
pub proof fn lemma_idx_view_insert(voters: Set<u64>, s: Set<u64>, x: u64)
    ensures idx_view(voters, s.insert(x)) == idx_view(voters, s).insert(rank(voters, x)),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let f = |v: u64| rank(voters, v);
    let s1 = s.insert(x);
    assert forall|y: int| #[trigger] idx_view(voters, s1).contains(y) implies idx_view(voters, s).insert(rank(voters, x)).contains(y) by {
        let a = choose|a: u64| s1.contains(a) && y == f(a);
        if a != x {
            assert(s.contains(a));
            assert(idx_view(voters, s).contains(y));
        }
    };
    assert forall|y: int| #[trigger] idx_view(voters, s).insert(rank(voters, x)).contains(y) implies idx_view(voters, s1).contains(y) by {
        if idx_view(voters, s).contains(y) {
            let a = choose|a: u64| s.contains(a) && y == f(a);
            assert(s1.contains(a));
            assert(idx_view(voters, s1).contains(y));
        } else {
            assert(y == rank(voters, x));
            assert(s1.contains(x));
            assert(idx_view(voters, s1).contains(y));
        }
    };
    assert(idx_view(voters, s1) =~= idx_view(voters, s).insert(rank(voters, x)));
}

/// The forward / reverse maps between raft ids and index-space keys.
pub open spec fn rank_key(voters: Set<u64>) -> spec_fn(u64) -> u64 {
    |x: u64| rank(voters, x) as u64
}

pub open spec fn unrank_key(voters: Set<u64>) -> spec_fn(u64) -> u64 {
    |k: u64| unrank(voters, k as int)
}

/// A rank never exceeds the id it ranks (there are at most `id` ids below it),
/// so it fits a u64.
pub proof fn lemma_rank_le_id(voters: Set<u64>, id: u64)
    ensures rank(voters, id) <= id,
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let below = voters.filter(|x: u64| x < id);
    let f = |x: u64| x as int;
    let img = below.map(f);
    let rg = Set::<int>::range(0, id as int);
    assert(below.injective_on(f));
    vstd::set_lib::lemma_map_size(below, img, f);
    assert(img.subset_of(rg)) by {
        assert forall|y: int| img.contains(y) implies rg.contains(y) by {
            let x = choose|x: u64| below.contains(x) && y == f(x);
        }
    }
    vstd::set_lib::lemma_len_subset(img, rg);
    vstd::set_lib::lemma_int_range(0, id as int);
}

/// A voter's key is in the index space and unranks back to the voter.
pub proof fn lemma_rank_key(voters: Set<u64>, id: u64)
    requires voters.contains(id),
    ensures
        rank_key(voters)(id) as int == rank(voters, id),
        unrank_key(voters)(rank_key(voters)(id)) == id,
{
    lemma_rank_bounds(voters, id);
    lemma_rank_le_id(voters, id);
    lemma_unrank_rank(voters, id);
    assert(rank_key(voters)(id) == rank(voters, id) as u64);
    assert(unrank_key(voters)(rank_key(voters)(id)) == unrank(voters, (rank(voters, id) as u64) as int));
}

pub open spec fn msg_view(voters: Set<u64>, m: Message) -> LRaftMessage {
    if m.msg_type == MessageType::MsgRequestVote {
        LRaftMessage::RequestVote {
            term: m.term as int,
            candidate: rank(voters, m.from),
            last_log_index: m.index as int,
            last_log_term: m.log_term as int,
            commit: m.commit as int,
            commit_term: m.commit_term as int,
        }
    } else if m.msg_type == MessageType::MsgRequestVoteResponse {
        LRaftMessage::VoteResponse {
            term: m.term as int,
            granted: !m.reject,
            voter: rank(voters, m.from),
            commit: m.commit as int,
            commit_term: m.commit_term as int,
        }
    } else if m.msg_type == MessageType::MsgAppend {
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: rank(voters, m.from),
            prev_index: m.index as int,
            prev_term: m.log_term as int,
            entry_term: if m.entries@.len() > 0 { m.entries@[0].term as int } else { 0int },
            value: if m.entries@.len() > 0 { value_view(m.entries@[0].data@) } else { 0int },
            has_entry: m.entries@.len() > 0,
            leader_commit: m.commit as int,
        }
    } else if m.msg_type == MessageType::MsgHeartbeat {
        LRaftMessage::AppendEntries {
            term: m.term as int,
            leader: rank(voters, m.from),
            prev_index: 0int,
            prev_term: 0int,
            entry_term: 0int,
            value: 0int,
            has_entry: false,
            leader_commit: m.commit as int,
        }
    } else if m.msg_type == MessageType::MsgAppendResponse {
        // a refusal's `index` is the rejected prev position (a hint for the
        // leader's backtrack), not a match claim: the spec's reject carries 0.
        // [A7] A success at index 0 claims nothing either (raft-rs's answer to a
        // stale leader under pre_vote / check_quorum, and its answer to an entry-less
        // append at prev 0): it reads as LRejectAppendEntries's refusal at 0.
        LRaftMessage::AppendResponse {
            term: m.term as int,
            success: !m.reject && m.index > 0,
            match_index: if m.reject { 0int } else { m.index as int },
            follower: rank(voters, m.from),
        }
    } else if m.msg_type == MessageType::MsgRequestPreVote {
        LRaftMessage::PreVote {
            term: m.term as int,
            candidate: rank(voters, m.from),
            last_log_index: m.index as int,
            last_log_term: m.log_term as int,
            commit: m.commit as int,
            commit_term: m.commit_term as int,
        }
    } else if m.msg_type == MessageType::MsgRequestPreVoteResponse {
        LRaftMessage::PreVoteResponse {
            term: m.term as int,
            granted: !m.reject,
            voter: rank(voters, m.from),
            commit: m.commit as int,
            commit_term: m.commit_term as int,
        }
    } else {
        // MsgHeartbeatResponse (and, vacuously, every unmodeled type)
        LRaftMessage::AppendResponse {
            term: m.term as int,
            success: true,
            match_index: 0int,
            follower: rank(voters, m.from),
        }
    }
}

// ---------------------------------------------------------------
// State view (pre-audit section 1)
// ---------------------------------------------------------------

/// PreCandidate is outside the gate (`pre_vote` is off); `role_inv` pins
/// it away, the view's reading of it is immaterial.
pub open spec fn role_view(s: StateRole) -> LServerRole {
    match s {
        StateRole::Follower => LServerRole::Follower,
        StateRole::Candidate => LServerRole::Candidate,
        StateRole::Leader => LServerRole::Leader,
        // [A7] a pre-candidate has changed no modeled state: it reads as a Follower
        StateRole::PreCandidate => LServerRole::Follower,
    }
}

/// The spec's `LSendAppendEntries` label for a wire append or heartbeat.
pub open spec fn send_label(voters: Set<u64>, m: Message) -> ActionLabel {
    ActionLabel::SendAppendEntries {
        follower: rank(voters, m.to),
        entry_term: if m.entries@.len() > 0 { m.entries@[0].term as int } else { 0int },
        entry_value: if m.entries@.len() > 0 { value_view(m.entries@[0].data@) } else { 0int },
        prev_log_index: m.index as int,
        prev_log_term: m.log_term as int,
        has_entry: m.entries@.len() > 0,
        leader_commit: m.commit as int,
    }
}

/// The ghost log after emitting `msgs[lo..hi]` as leader sends: one
/// (Tick, Send, Close) triple per message, in order.
pub open spec fn emit_log(voters: Set<u64>, log: Seq<GEntry>, msgs: Seq<Message>, lo: int, hi: int) -> Seq<GEntry>
    decreases hi - lo,
{
    if lo >= hi {
        log
    } else {
        emit_log(voters, log, msgs, lo, hi - 1)
            .push(GEntry::Tick)
            .push(GEntry::Send(rank(voters, msgs[hi - 1].to), msg_view(voters, msgs[hi - 1])))
            .push(GEntry::Close(send_label(voters, msgs[hi - 1])))
    }
}

/// `RaftLog::maybe_append`'s accept case, as a predicate on the conflict
/// position it found (its functional contract, restated for the lemma above).
pub open spec fn append_conflict<T: Storage>(rl0: crate::ports::raftrs::raft_log::RaftLog<T>,
    rl: crate::ports::raftrs::raft_log::RaftLog<T>, m: Message, conflict: int) -> bool {
    let ents = m.entries@;
    let idx = m.index as int;
    let lni = idx + ents.len();
    &&& conflict == 0 ==> {
        &&& rl.log_view() == rl0.log_view()
        &&& forall|k: int| 0 <= k < ents.len() ==>
                rl0.spec_match_term((#[trigger] ents[k]).index as int, ents[k].term as int)
    }
    &&& conflict != 0 ==> {
        &&& idx + 1 <= conflict <= lni
        &&& conflict > rl0.committed
        &&& forall|k: int| 0 <= k < conflict - idx - 1 ==>
                rl0.spec_match_term((#[trigger] ents[k]).index as int, ents[k].term as int)
        &&& !rl0.spec_match_term(conflict, ents[conflict - idx - 1].term as int)
        &&& rl.spec_last_index() == lni
        &&& rl.log_view() == rl0.log_view().take(conflict - 1) + ents_view(ents.skip(conflict - idx - 1))
    }
}

/// The open group was opened by a VoteResponse with these term / grant /
/// voter fields (the commit fields free): `poll`'s trigger binding.
pub open spec fn vote_resp_trigger(log: Seq<GEntry>, term: int, granted: bool, voter: int) -> bool {
    match seg_trigger(log) {
        Some(GEntry::Recv(_, LRaftMessage::VoteResponse { term: t, granted: g, voter: v, .. })) =>
            t == term && g == granted && v == voter,
        _ => false,
    }
}

/// A log ending in a dangling opener on top of `l0`: the shape a handler
/// leaves when it opened a group for a message and then did nothing.
pub open spec fn dangling_opener(log: Seq<GEntry>, l0: Seq<GEntry>) -> bool {
    &&& log.len() == l0.len() + 1
    &&& log == l0.push(log.last())
    &&& is_opener(log.last())
}

/// The log only grows: `post` extends `pre`.
pub open spec fn log_grows(pre: Seq<GEntry>, post: Seq<GEntry>) -> bool {
    &&& post.len() >= pre.len()
    &&& post.take(pre.len() as int) == pre
}

pub proof fn lemma_log_grows_trans(a: Seq<GEntry>, b: Seq<GEntry>, c: Seq<GEntry>)
    requires log_grows(a, b), log_grows(b, c),
    ensures log_grows(a, c),
{
    assert(c.take(a.len() as int) =~= a) by {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c.take(a.len() as int)[i] == a[i] by {
            assert(c.take(b.len() as int)[i] == b[i]);
            assert(b.take(a.len() as int)[i] == a[i]);
        }
    }
}

pub proof fn lemma_log_grows_push(a: Seq<GEntry>, e: GEntry)
    ensures log_grows(a, a.push(e)),
{
    assert(a.push(e).take(a.len() as int) =~= a);
}

pub proof fn lemma_log_grows_keeps(a: Seq<GEntry>, b: Seq<GEntry>, k: int)
    requires log_grows(a, b), 0 <= k < a.len(),
    ensures b[k] == a[k],
{
    assert(b.take(a.len() as int)[k] == a[k]);
}

/// The exec fields the ghost operations leave alone: everything but `log`.
pub open spec fn ghost_frame<T: Storage>(pre: &Raft<T>, post: &Raft<T>) -> bool {
    &&& post.r == pre.r
    &&& post.prs == pre.prs
    &&& post.msgs == pre.msgs
    &&& post.c == pre.c
    &&& post.votes_g == pre.votes_g
    &&& post.match_g == pre.match_g
    &&& post.next_g == pre.next_g
}

impl<T: Storage> Raft<T> {
    /// The current voters (the gate keeps the configuration simple: no
    /// outgoing half, no learners).
    pub open spec fn voters(&self) -> Set<u64> {
        self.prs.conf.voters.incoming_view()
    }

    /// alpha: the node as the spec's per-server state. `has_voted` is
    /// `vote != INVALID_ID` (raft-rs encodes "no vote" as id 0, which the
    /// gate keeps out of the id space: `config_in_gate_spec`); the
    /// candidate / leader bookkeeping is read from the ghost shadows.
    pub open spec fn state_view(&self) -> LState {
        LState {
            current_term: self.r.term as int,
            role: role_view(self.r.state),
            has_voted: self.r.vote != 0,
            voted_for: if self.r.vote == 0 { 0int } else { rank(self.voters(), self.r.vote) },
            log: self.r.raft_log.log_view(),
            commit_index: self.r.raft_log.committed as int,
            votes_granted: self.votes_g@,
            match_index: self.match_g@,
            next_index: self.next_g@,
        }
    }

    /// Coupling: the ghost log replays to the state view.
    pub open spec fn coupled(&self) -> bool {
        replay(self.log@) == self.state_view()
    }

    /// The ghost constants agree with the configuration: this node's id,
    /// the voter set, and the majority threshold (`util::majority`).
    pub open spec fn c_bound(&self) -> bool {
        &&& self.c@.my_id == rank(self.voters(), self.r.id)
        &&& self.c@.servers == Set::<int>::range(0, self.voters().len() as int)
        &&& self.c@.quorum_size == (self.voters().len() / 2 + 1) as int
    }

    /// V1: the votes the tracker has recorded as granted (as server indices).
    pub open spec fn votes_view(&self) -> Set<int> {
        idx_view(self.voters(), self.prs.votes@.dom().filter(|id: u64| self.prs.votes@[id]))
    }

    /// V2: the followers' matched positions, without this node's own entry
    /// and without the zeros a fresh leader starts from (the spec's
    /// `match_index` starts empty and only ever records acknowledged
    /// positions, which are >= 1).
    pub open spec fn match_view(&self) -> Map<u64, u64> {
        Map::new(
            self.match_ids().map_by(rank_key(self.voters()), unrank_key(self.voters())),
            |k: u64| self.prs.progress@[unrank(self.voters(), k as int)].matched,
        )
    }

    /// The raft ids the match view records.
    pub open spec fn match_ids(&self) -> Set<u64> {
        self.prs.progress@.dom().filter(|id: u64| id != self.r.id && self.prs.progress@[id].matched > 0)
    }

    /// The ghost shadows agree with the tracker in the role that reads them
    /// (pre-audit V1/V2): a candidate's votes and a leader's match table.
    /// In the other roles the shadows are frozen at what the spec's own
    /// transitions left (`reset` sets votes to {} or {self}, match to {}).
    pub open spec fn role_inv(&self) -> bool {
        &&& self.r.state == StateRole::Candidate ==> self.votes_g@ == self.votes_view()
        &&& self.r.state == StateRole::Leader ==> self.match_g@ == self.match_view()
        // [A7] outside a candidacy the tally is empty (the spec only fills it from
        // Timeout; StepDown / LoseElection clear it): what lets a pre-candidate's
        // unmarked tally leave no ghost trace
        &&& (self.r.state == StateRole::Follower || self.r.state == StateRole::PreCandidate) ==> self.votes_g@ == Set::<int>::empty()
    }

    /// The role-dependent part of the gate, broken while an inner mutator
    /// (reset, become_*) is half way through a role change.
    pub open spec fn gate_role(&self) -> bool {
        // a candidate or leader holds its own vote (raft-rs votes for itself
        // when it campaigns; the vote only moves at a term change)
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::Leader) ==> self.r.vote == self.r.id
        // [0b-0] a candidate or leader is past term 0 (it incremented the term to campaign);
        // what keeps the leader's `maybe_commit` term match inside the log
        &&& (self.r.state == StateRole::Candidate || self.r.state == StateRole::Leader) ==> self.r.term >= 1
        // a leader's progress table stays inside its (append-only) log
        &&& self.r.state == StateRole::Leader ==> forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) ==>
                self.prs.progress@[id].matched <= self.r.raft_log.spec_last_index()
                && self.prs.progress@[id].next_idx <= self.r.raft_log.spec_last_index() + 1
    }

    /// The first-submission gate as state: what `RawNode::new_gated` checks
    /// or copies from a gated `Config`, and what no in-gate step changes.
    pub open spec fn gate(&self) -> bool {
        &&& self.gate_base()
        &&& self.gate_role()
    }

    pub open spec fn gate_base(&self) -> bool {
        &&& self.r.id != 0
        &&& self.r.raft_log.uncompacted()
        // [0b-0] the store serves committed reads synchronously (raft-rs aborts otherwise)
        &&& self.r.raft_log.store.synchronous()
        &&& self.r.raft_log.spec_last_index() >= 0
        &&& self.r.pending_request_snapshot == INVALID_INDEX
        &&& self.r.max_msg_size == 0
        &&& !self.r.skip_bcast_commit
        &&& !self.r.batch_append
        &&& self.prs.conf.voters.outgoing_view() == Set::<u64>::empty()
        &&& self.prs.conf.learners@ == Set::<u64>::empty()
        &&& self.prs.conf.learners_next@ == Set::<u64>::empty()
        &&& !self.prs.conf.auto_leave
        &&& self.prs.progress@.dom() == self.voters()
        &&& self.voters().contains(self.r.id)
        &&& self.prs.votes@.dom().subset_of(self.voters())
        // no progress asks for, sends, or awaits a snapshot (snapshots are gated)
        &&& forall|id: u64| #[trigger] self.prs.progress@.contains_key(id) ==>
                self.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
                && self.prs.progress@[id].pending_snapshot == 0
                && self.prs.progress@[id].state != ProgressState::Snapshot
    }

    /// The role-independent core of `inv_mid`: what every inner mutator
    /// keeps, whatever role it is moving the node to.
    pub open spec fn inv_core(&self) -> bool {
        &&& self.wf()
        &&& self.gate_base()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.wire_ok()
        &&& log_inv(self.log@, self.c@)
        &&& log_wf(self.log@)
        &&& routed(self.log@)
    }

    /// Routing tickets. A segment with no sends routes trivially; a segment
    /// whose sends all go to `d` routes under any label that admits `d`.
    pub proof fn lemma_seg_dsts_ok_no_sends(&self, label: ActionLabel)
        requires seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
        ensures seg_dsts_ok(self.log@, label),
    {
        lemma_no_send_entries(self.log@, last_boundary(self.log@), self.log@.len() as int);
    }

    pub proof fn lemma_seg_dsts_ok_to(&self, d: int, label: ActionLabel)
        requires
            seg_sends_to(self.log@, d),
            dst_ok(label, seg_trigger(self.log@), d),
        ensures seg_dsts_ok(self.log@, label),
    {
    }

    /// The open segment is at a boundary: no write and no send since the
    /// last opener or close (a fresh group, or a group whose previous action
    /// just closed).
    pub open spec fn at_boundary(&self) -> bool {
        &&& seg_state(self.log@) == replay(self.log@)
        &&& seg_sends(self.log@) == Seq::<LRaftMessage>::empty()
    }

    /// The RequestVote this node broadcasts when it campaigns, as the spec
    /// sees it (LTimeout's one sent packet).
    pub open spec fn rv_view(&self) -> LRaftMessage {
        let last = self.r.raft_log.spec_last_index();
        let committed = self.r.raft_log.committed as int;
        LRaftMessage::RequestVote {
            term: self.r.term as int,
            candidate: rank(self.voters(), self.r.id),
            last_log_index: last,
            last_log_term: if last == 0 { 0int } else { self.r.raft_log.spec_term_at(last) },
            commit: committed,
            commit_term: if committed == 0 { 0int } else { self.r.raft_log.spec_term_at(committed) },
        }
    }

    /// [A7] The PreVote this node broadcasts when it pre-campaigns (LPreVote's
    /// one sent packet): the RequestVote it would send, asked for the next term.
    pub open spec fn pv_view(&self) -> LRaftMessage {
        let last = self.r.raft_log.spec_last_index();
        let committed = self.r.raft_log.committed as int;
        LRaftMessage::PreVote {
            term: self.r.term as int + 1,
            candidate: rank(self.voters(), self.r.id),
            last_log_index: last,
            last_log_term: if last == 0 { 0int } else { self.r.raft_log.spec_term_at(last) },
            commit: committed,
            commit_term: if committed == 0 { 0int } else { self.r.raft_log.spec_term_at(committed) },
        }
    }

    /// Emission rule E1: every message of a modeled type queued for the wire
    /// is this node's and a copy of a `Send` recorded in the ghost log.
    /// [A7-1] A message of an unmodeled type (pre-vote, forwarded proposal,
    /// transfer, timeout-now) carries no obligation: it is a wire message
    /// with zero semantic sends (BR1 with k = 0), outside the certificate;
    /// the receiving node never opens a `Recv` group for it either.
    pub open spec fn wire_ok(&self) -> bool {
        forall|i: int| 0 <= i < self.msgs@.len() ==> self.wire_msg_ok(#[trigger] self.msgs@[i])
    }

    /// What E1 asks of one queued message.
    pub open spec fn wire_msg_ok(&self, m: Message) -> bool {
        modeled_msg_type(m.msg_type) ==> (m.from == self.r.id && self.wire_recorded(m))
    }

    /// The `Send` a queued wire message copies: same view, and the same
    /// destination unless it is a broadcast (RequestVote copies go to every
    /// server from one semantic send).
    pub open spec fn wire_recorded(&self, m: Message) -> bool {
        exists|k: int, d: int| 0 <= k < self.log@.len()
            && self.log@[k] == GEntry::Send(d, msg_view(self.voters(), m))
            && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(self.voters(), m.to))
    }

    /// The mid-action invariant: everything `inv` says except that the log
    /// is fully closed. What the port's inner mutators (reset, become_*)
    /// require and preserve while a segment is open.
    pub open spec fn inv_mid(&self) -> bool {
        &&& self.wf()
        &&& self.gate()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.role_inv()
        &&& self.wire_ok()
        &&& log_inv(self.log@, self.c@)
        &&& log_wf(self.log@)
        &&& routed(self.log@)
    }

    /// The handler-boundary invariant. Deliberately broken mid-action
    /// (an open segment); re-established at every `close_seg`.
    pub open spec fn inv(&self) -> bool {
        &&& self.inv_mid()
        &&& fully_closed(self.log@)
    }

    /// The open segment is untouched: same start state, same sends so far,
    /// same trigger.
    pub open spec fn seg_frame(pre: &Raft<T>, post: &Raft<T>) -> bool {
        &&& seg_state(post.log@) == seg_state(pre.log@)
        &&& seg_sends(post.log@) == seg_sends(pre.log@)
        &&& seg_trigger(post.log@) == seg_trigger(pre.log@)
    }

    /// The ghost fields the leader's own sends never touch (the log grows).
    pub open spec fn same_ghost(pre: &Raft<T>, post: &Raft<T>) -> bool {
        &&& post.c == pre.c
        &&& post.votes_g == pre.votes_g
        &&& post.match_g == pre.match_g
        &&& post.next_g == pre.next_g
    }

    /// `inv` without `wire_ok`: what holds between a `RaftCore` send and the
    /// `ghost_emit` that records it.
    pub open spec fn inv_but_wire(&self) -> bool {
        &&& self.wf()
        &&& self.gate()
        &&& self.c_bound()
        &&& self.coupled()
        &&& self.role_inv()
        &&& log_inv(self.log@, self.c@)
        &&& log_wf(self.log@)
        &&& routed(self.log@)
        &&& fully_closed(self.log@)
    }

    /// What a `RaftCore` sender leaves behind for `ghost_emit`: the node is
    /// [A7-3] A commit-group assignment changes no modeled state: `inv`
    /// survives one progress's `commit_group_id` moving (everything else equal).
    pub proof fn lemma_inv_after_group_change(pre: &Raft<T>, post: &Raft<T>, id: u64)
        requires
            pre.inv(),
            pre.prs.progress@.contains_key(id),
            post.prs.progress@ == pre.prs.progress@.insert(id, crate::ports::raftrs::Progress {
                commit_group_id: post.prs.progress@[id].commit_group_id, ..pre.prs.progress@[id] }),
            post.prs == (crate::ports::raftrs::ProgressTracker { progress: post.prs.progress, ..pre.prs }),
            post.r == pre.r, post.msgs == pre.msgs, post.log == pre.log, post.c == pre.c,
            post.votes_g == pre.votes_g, post.match_g == pre.match_g, post.next_g == pre.next_g,
        ensures post.inv(),
    {
        assert(post.prs.progress@[id].wf());
        crate::ports::raftrs::ProgressTracker::lemma_wf_insert(pre.prs, post.prs, id, post.prs.progress@[id]);
        assert(post.prs.progress@.dom() =~= pre.prs.progress@.dom());
        assert forall|k: u64| #[trigger] post.prs.progress@.contains_key(k) implies
            pre.prs.progress@.contains_key(k)
            && post.prs.progress@[k].matched == pre.prs.progress@[k].matched
            && post.prs.progress@[k].next_idx == pre.prs.progress@[k].next_idx
            && post.prs.progress@[k].pending_request_snapshot == pre.prs.progress@[k].pending_request_snapshot
            && post.prs.progress@[k].pending_snapshot == pre.prs.progress@[k].pending_snapshot
            && post.prs.progress@[k].state == pre.prs.progress@[k].state by {}
        assert(post.voters() == pre.voters());
        assert(post.match_ids() =~= pre.match_ids());
        assert(post.match_view() =~= pre.match_view());
        assert(post.wf());
        assert(post.gate_base());
        assert(post.gate_role());
        assert(post.c_bound());
        assert(post.state_view() == pre.state_view());
        assert(post.coupled());
        assert(post.role_inv());
        assert(post.wire_ok()) by {
            assert forall|i: int| 0 <= i < post.msgs@.len() implies post.wire_msg_ok(#[trigger] post.msgs@[i]) by {
                assert(pre.wire_msg_ok(pre.msgs@[i]));
            }
        }
    }

    /// [A7-4] The activity sweep of `check_quorum` (`quorum_recently_active`)
    /// touches only `recent_active`, a field no view reads: `inv` survives it.
    pub proof fn lemma_inv_after_recent_active(pre: &Raft<T>, post: &Raft<T>)
        requires
            pre.inv(),
            post.prs.progress@.dom() == pre.prs.progress@.dom(),
            forall|id: u64| #[trigger] post.prs.progress@.contains_key(id) ==>
                post.prs.progress@[id] == (crate::ports::raftrs::Progress {
                    recent_active: post.prs.progress@[id].recent_active, ..pre.prs.progress@[id] }),
            post.prs == (crate::ports::raftrs::ProgressTracker { progress: post.prs.progress, ..pre.prs }),
            post.r == pre.r, post.msgs == pre.msgs, post.log == pre.log, post.c == pre.c,
            post.votes_g == pre.votes_g, post.match_g == pre.match_g, post.next_g == pre.next_g,
        ensures post.inv(),
    {
        assert forall|k: u64| #[trigger] post.prs.progress@.contains_key(k) implies
            pre.prs.progress@.contains_key(k)
            && post.prs.progress@[k].wf()
            && post.prs.progress@[k].matched == pre.prs.progress@[k].matched
            && post.prs.progress@[k].next_idx == pre.prs.progress@[k].next_idx
            && post.prs.progress@[k].pending_request_snapshot == pre.prs.progress@[k].pending_request_snapshot
            && post.prs.progress@[k].pending_snapshot == pre.prs.progress@[k].pending_snapshot
            && post.prs.progress@[k].state == pre.prs.progress@[k].state by {
            assert(pre.prs.progress@[k].wf());
        }
        assert(post.prs.wf());
        assert(post.voters() == pre.voters());
        assert(post.match_ids() =~= pre.match_ids());
        assert(post.match_view() =~= pre.match_view());
        assert(post.wf());
        assert(post.gate_base());
        assert(post.gate_role());
        assert(post.c_bound());
        assert(post.state_view() == pre.state_view());
        assert(post.coupled());
        assert(post.role_inv());
        assert(post.wire_ok()) by {
            assert forall|i: int| 0 <= i < post.msgs@.len() implies post.wire_msg_ok(#[trigger] post.msgs@[i]) by {
                assert(pre.wire_msg_ok(pre.msgs@[i]));
            }
        }
    }

    /// `inv` except for the wire (the progress of `to` moved inside the
    /// bounds `send_post` keeps), and the queue grew by its sends.
    pub proof fn lemma_after_send(pre: &Raft<T>, post: &Raft<T>, to: u64)
        requires
            pre.wf(), pre.gate(), pre.c_bound(), pre.coupled(), pre.role_inv(),
            pre.r.state == StateRole::Leader,
            pre.prs.progress@.contains_key(to),
            post.r == pre.r,
            post.log == pre.log, post.c == pre.c, post.votes_g == pre.votes_g,
            post.match_g == pre.match_g, post.next_g == pre.next_g,
            post.prs.progress@ == pre.prs.progress@.insert(to, post.prs.progress@[to]),
            post.prs == (crate::ports::raftrs::ProgressTracker { progress: post.prs.progress, ..pre.prs }),
            post.prs.wf(),
            pre.r.send_post(pre.prs.progress@[to], post.prs.progress@[to]),
        ensures
            post.wf(), post.gate(), post.c_bound(), post.coupled(), post.role_inv(),
            post.prs.progress@.dom() == pre.prs.progress@.dom(),
    {
        assert(post.prs.progress@.dom() =~= pre.prs.progress@.dom());
        assert forall|id: u64| #[trigger] pre.prs.progress@.contains_key(id) implies
            post.prs.progress@[id].matched == pre.prs.progress@[id].matched
            && post.prs.progress@[id].pending_request_snapshot == INVALID_INDEX
            && post.prs.progress@[id].pending_snapshot == 0
            && post.prs.progress@[id].state != ProgressState::Snapshot
            && post.prs.progress@[id].matched <= post.r.raft_log.spec_last_index()
            && post.prs.progress@[id].next_idx <= post.r.raft_log.spec_last_index() + 1 by {
            if id != to {
                assert(post.prs.progress@[id] == pre.prs.progress@[id]);
            }
        }
        Self::lemma_match_view_same(pre, post);
        assert(post.gate_base());
        assert(post.gate_role());
        assert(post.role_inv());
        assert(post.wf());
    }

    /// The match view only reads `matched`: progress updates that leave it
    /// alone (a send, a heartbeat acknowledgement) leave the view alone.
    pub proof fn lemma_match_view_same(pre: &Raft<T>, post: &Raft<T>)
        requires
            post.r.id == pre.r.id,
            post.prs.conf == pre.prs.conf,
            post.prs.progress@.dom() == pre.prs.progress@.dom(),
            post.prs.progress@.dom() == post.voters(),
            forall|id: u64| #[trigger] pre.prs.progress@.contains_key(id) && id != pre.r.id ==>
                post.prs.progress@[id].matched == pre.prs.progress@[id].matched,
        ensures
            post.match_view() == pre.match_view(),
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        assert(post.match_ids() =~= pre.match_ids());
        assert(post.voters() == pre.voters());
        assert forall|k: u64| #[trigger] post.match_view().dom().contains(k) implies
            post.match_view()[k] == pre.match_view()[k] by {
            let id = unrank_key(post.voters())(k);
            assert(post.match_ids().contains(id));
        }
        assert(post.match_view() =~= pre.match_view());
    }

    /// A message this leader may put on the wire, as `RaftCore`'s senders
    /// characterize it, addressed to a configured peer other than itself.
    pub open spec fn leader_send_ok(&self, m: Message) -> bool {
        &&& self.prs.progress@.contains_key(m.to)
        &&& m.to != self.r.id
        &&& (self.r.append_send_ok(m, m.to)
            || self.r.heartbeat_send_ok(m, m.to, self.prs.progress@[m.to].matched))
    }

    // -----------------------------------------------------------
    // Ghost-only operations
    // -----------------------------------------------------------

    /// `wire_ok` only needs the log to keep what it has: a push keeps it.
    /// `wire_recorded` on a log prefix.
    pub open spec fn wire_recorded_in(&self, l: Seq<GEntry>, m: Message) -> bool {
        exists|k: int, d: int| 0 <= k < l.len()
            && l[k] == GEntry::Send(d, msg_view(self.voters(), m))
            && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(self.voters(), m.to))
    }

    /// `wire_msg_ok` on a log prefix.
    pub open spec fn wire_msg_ok_in(&self, l: Seq<GEntry>, m: Message) -> bool {
        modeled_msg_type(m.msg_type) ==> (m.from == self.r.id && self.wire_recorded_in(l, m))
    }

    pub proof fn lemma_wire_ok_push(&self, l: Seq<GEntry>, e: GEntry)
        requires
            self.log@ == l.push(e),
            forall|i: int| 0 <= i < self.msgs@.len() ==> self.wire_msg_ok_in(l, #[trigger] self.msgs@[i]),
        ensures
            self.wire_ok(),
    {
        assert forall|i: int| 0 <= i < self.msgs@.len() implies self.wire_msg_ok(#[trigger] self.msgs@[i]) by {
            let m = self.msgs@[i];
            if modeled_msg_type(m.msg_type) {
                let (k, d) = choose|k: int, d: int| 0 <= k < l.len()
                    && l[k] == GEntry::Send(d, msg_view(self.voters(), m))
                    && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(self.voters(), m.to));
                assert(self.log@[k] == l[k]);
            }
        }
    }

    /// Opens a message-triggered group with the received message's view.
    pub fn open_recv(&mut self, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).inv(),
        ensures
            self.log@ == old(self).log@.push(GEntry::Recv(src, m)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == replay(old(self).log@),
            seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.log@) == Option::Some(GEntry::Recv(src, m)),
            self.coupled(),
            self.inv_mid(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Recv(src, m)));
        proof {
            lemma_seg_open(l, GEntry::Recv(src, m), self.c@);
            lemma_routed_push_non_close(l, GEntry::Recv(src, m));
            self.lemma_wire_ok_push(l, GEntry::Recv(src, m));
        }
    }

    /// `open_recv` for a wire message, a no-op for a local one (raft-rs
    /// reads term 0 as local): `step`'s entry.
    pub fn open_recv_if(&mut self, Ghost(wire): Ghost<bool>, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).inv(),
        ensures
            wire ==> self.log@ == old(self).log@.push(GEntry::Recv(src, m)),
            !wire ==> self.log@ == old(self).log@,
            wire ==> seg_trigger(self.log@) == Option::Some(GEntry::Recv(src, m)),
            !wire ==> fully_closed(self.log@),
            replay(self.log@) == replay(old(self).log@),
            self.at_boundary(),
            self.inv_mid(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(if wire { l.push(GEntry::Recv(src, m)) } else { l });
        proof {
            if wire {
                lemma_seg_open(l, GEntry::Recv(src, m), self.c@);
                lemma_routed_push_non_close(l, GEntry::Recv(src, m));
                self.lemma_wire_ok_push(l, GEntry::Recv(src, m));
            } else {
                crate::protocol::Raft::ghost_log::lemma_fully_closed_props(l);
            }
        }
    }

    /// [A7] `open_recv_if` for a log that is closed only when the receipt is
    /// recorded: a pre-vote answer that won ran the election (which closed the
    /// log) and is then received again for the commit position it may carry.
    pub fn reopen_recv_if(&mut self, Ghost(wire): Ghost<bool>, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).inv_mid(),
            wire ==> fully_closed(old(self).log@),
        ensures
            wire ==> self.log@ == old(self).log@.push(GEntry::Recv(src, m)),
            !wire ==> self.log@ == old(self).log@,
            wire ==> seg_trigger(self.log@) == Option::Some(GEntry::Recv(src, m)),
            wire ==> self.at_boundary(),
            replay(self.log@) == replay(old(self).log@),
            self.inv_mid(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(if wire { l.push(GEntry::Recv(src, m)) } else { l });
        proof {
            if wire {
                lemma_seg_open(l, GEntry::Recv(src, m), self.c@);
                lemma_routed_push_non_close(l, GEntry::Recv(src, m));
                self.lemma_wire_ok_push(l, GEntry::Recv(src, m));
            }
        }
    }

    /// Opens a spontaneous group (timer, client input, leader-driven push).
    pub fn open_tick(&mut self)
        requires
            old(self).inv(),
        ensures
            self.log@ == old(self).log@.push(GEntry::Tick),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == replay(old(self).log@),
            seg_sends(self.log@) == Seq::<LRaftMessage>::empty(),
            seg_trigger(self.log@) == Option::Some(GEntry::Tick),
            self.coupled(),
            self.inv_mid(),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Tick));
        proof {
            lemma_seg_open(l, GEntry::Tick, self.c@);
            lemma_routed_push_non_close(l, GEntry::Tick);
            self.lemma_wire_ok_push(l, GEntry::Tick);
        }
    }

    /// Records one write to protocol state. Appended right after the
    /// port's own write; the caller re-establishes `coupled`.
    pub fn ghost_set(&mut self, Ghost(f): Ghost<LogField>, Ghost(v): Ghost<LogValue>)
        requires
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            self.log@ == old(self).log@.push(GEntry::Set(f, v)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == apply_set(replay(old(self).log@), f, v),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            forall|d: int| #[trigger] seg_sends_to(old(self).log@, d) ==> seg_sends_to(self.log@, d),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Set(f, v)));
        proof {
            lemma_seg_set(l, f, v, self.c@);
            if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Set(f, v)); }
            if routed(l) { lemma_routed_push_non_close(l, GEntry::Set(f, v)); }
            lemma_last_boundary_push_non_close(l, GEntry::Set(f, v));
            assert forall|d: int| #[trigger] seg_sends_to(l, d) implies seg_sends_to(self.log@, d) by {
                assert forall|t: int| last_boundary(self.log@) <= t < self.log@.len() && (#[trigger] self.log@[t]) is Send
                    implies self.log@[t]->Send_0 == d by {
                    assert(self.log@[t] == l[t]);
                }
            }
        }
    }

    /// Records a semantic send. The wire copy (`msgs.push`) is the port's
    /// own statement; `wire_ok` binds it to this entry.
    pub fn ghost_send(&mut self, Ghost(dst): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            self.log@ == old(self).log@.push(GEntry::Send(dst, m)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@).push(m),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            self.log@[self.log@.len() - 1] == GEntry::Send(dst, m),
            seg_sends(old(self).log@) == Seq::<LRaftMessage>::empty() ==> seg_sends_to(self.log@, dst),
            seg_sends_to(old(self).log@, dst) ==> seg_sends_to(self.log@, dst),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(self.log@.push(GEntry::Send(dst, m)));
        proof {
            lemma_seg_send(l, dst, m, self.c@);
            if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Send(dst, m)); }
            if routed(l) { lemma_routed_push_non_close(l, GEntry::Send(dst, m)); }
            Self::lemma_seg_sends_to_push_send(l, dst, m);
        }
    }

    /// Pushing `Send(dst, _)` keeps (or, from an empty segment, establishes)
    /// "all sends go to dst".
    pub proof fn lemma_seg_sends_to_push_send(l: Seq<GEntry>, dst: int, m: LRaftMessage)
        ensures
            seg_sends(l) == Seq::<LRaftMessage>::empty() ==> seg_sends_to(l.push(GEntry::Send(dst, m)), dst),
            seg_sends_to(l, dst) ==> seg_sends_to(l.push(GEntry::Send(dst, m)), dst),
    {
        let e = GEntry::Send(dst, m);
        let p = l.push(e);
        lemma_last_boundary_push_non_close(l, e);
        if seg_sends(l) == Seq::<LRaftMessage>::empty() {
            lemma_no_send_entries(l, last_boundary(l), l.len() as int);
        }
        if seg_sends(l) == Seq::<LRaftMessage>::empty() || seg_sends_to(l, dst) {
            assert forall|t: int| last_boundary(p) <= t < p.len() && (#[trigger] p[t]) is Send
                implies p[t]->Send_0 == dst by {
                if t < l.len() { assert(p[t] == l[t]); }
            }
        }
    }

    /// Closes the open segment as one atomic action.
    pub fn close_seg(&mut self, Ghost(label): Ghost<ActionLabel>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
            action_holds(label, seg_state(old(self).log@), replay(old(self).log@),
                         old(self).c@, seg_sends(old(self).log@)),
            label_compatible(label, seg_trigger(old(self).log@)),
            seg_dsts_ok(old(self).log@, label),
        ensures
            self.log@ == old(self).log@.push(GEntry::Close(label)),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            fully_closed(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.at_boundary(),
            self.coupled(),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        proof { lemma_seg_close(l, label, self.c@); }
        self.log = Ghost(self.log@.push(GEntry::Close(label)));
        proof {
            crate::protocol::Raft::ghost_log::lemma_fully_closed_props(self.log@);
            if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Close(label)); }
            if routed(l) { lemma_routed_push_close(l, label); }
        }
    }

    /// `ghost_set` under a ghost condition (the write happened iff `cond`;
    /// the exec statement decided, the ghost side follows).
    pub fn ghost_set_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(f): Ghost<LogField>, Ghost(v): Ghost<LogValue>)
        requires
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            cond ==> self.log@ == old(self).log@.push(GEntry::Set(f, v)),
            !cond ==> self.log@ == old(self).log@,
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == (if cond { apply_set(replay(old(self).log@), f, v) } else { replay(old(self).log@) }),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == seg_sends(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            forall|d: int| #[trigger] seg_sends_to(old(self).log@, d) ==> seg_sends_to(self.log@, d),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(if cond { l.push(GEntry::Set(f, v)) } else { l });
        proof {
            if cond {
                lemma_seg_set(l, f, v, self.c@);
                if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Set(f, v)); }
                if routed(l) { lemma_routed_push_non_close(l, GEntry::Set(f, v)); }
                lemma_last_boundary_push_non_close(l, GEntry::Set(f, v));
                assert forall|d: int| #[trigger] seg_sends_to(l, d) implies seg_sends_to(self.log@, d) by {
                    assert forall|t: int| last_boundary(self.log@) <= t < self.log@.len() && (#[trigger] self.log@[t]) is Send
                        implies self.log@[t]->Send_0 == d by {
                        assert(self.log@[t] == l[t]);
                    }
                }
            }
        }
    }

    /// `ghost_send` under a ghost condition.
    pub fn ghost_send_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(dst): Ghost<int>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
        ensures
            cond ==> self.log@ == old(self).log@.push(GEntry::Send(dst, m)),
            !cond ==> self.log@ == old(self).log@,
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_state(self.log@) == seg_state(old(self).log@),
            seg_sends(self.log@) == (if cond { seg_sends(old(self).log@).push(m) } else { seg_sends(old(self).log@) }),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            cond ==> self.log@[self.log@.len() - 1] == GEntry::Send(dst, m),
            (cond && seg_sends(old(self).log@) == Seq::<LRaftMessage>::empty()) ==> seg_sends_to(self.log@, dst),
            (cond && seg_sends_to(old(self).log@, dst)) ==> seg_sends_to(self.log@, dst),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        self.log = Ghost(if cond { l.push(GEntry::Send(dst, m)) } else { l });
        proof {
            if cond {
                lemma_seg_send(l, dst, m, self.c@);
                if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Send(dst, m)); }
                if routed(l) { lemma_routed_push_non_close(l, GEntry::Send(dst, m)); }
                Self::lemma_seg_sends_to_push_send(l, dst, m);
            }
        }
    }

    /// `close_seg` under a ghost condition; when the condition is false the
    /// segment must already be at a boundary (nothing to close).
    pub fn close_seg_if(&mut self, Ghost(cond): Ghost<bool>, Ghost(label): Ghost<ActionLabel>)
        requires
            old(self).coupled(),
            log_inv(old(self).log@, old(self).c@),
            log_wf(old(self).log@),
            cond ==> action_holds(label, seg_state(old(self).log@), replay(old(self).log@),
                                  old(self).c@, seg_sends(old(self).log@)),
            cond ==> label_compatible(label, seg_trigger(old(self).log@)),
            cond ==> seg_dsts_ok(old(self).log@, label),
        ensures
            cond ==> self.log@ == old(self).log@.push(GEntry::Close(label)),
            !cond ==> self.log@ == old(self).log@,
            cond ==> fully_closed(self.log@),
            cond ==> self.at_boundary(),
            log_inv(self.log@, self.c@),
            log_wf(self.log@),
            replay(self.log@) == replay(old(self).log@),
            seg_trigger(self.log@) == seg_trigger(old(self).log@),
            self.coupled(),
            old(self).wire_ok() ==> self.wire_ok(),
            routed(old(self).log@) ==> routed(self.log@),
            ghost_frame(old(self), self),
    {
        let ghost l = self.log@;
        proof { if cond { lemma_seg_close(l, label, self.c@); } }
        self.log = Ghost(if cond { l.push(GEntry::Close(label)) } else { l });
        proof {
            if cond {
                crate::protocol::Raft::ghost_log::lemma_fully_closed_props(self.log@);
                if old(self).wire_ok() { self.lemma_wire_ok_push(l, GEntry::Close(label)); }
                if routed(l) { lemma_routed_push_close(l, label); }
            }
        }
    }

    /// `wire_ok` after one wire push followed by its `ghost_send`.
    pub proof fn lemma_wire_ok_send(&self, pre: Raft<T>, x: Message)
        requires
            pre.wire_ok(),
            pre.r.id == self.r.id,
            self.msgs@ == pre.msgs@.push(x),
            self.log@ == pre.log@.push(GEntry::Send(rank(self.voters(), x.to), msg_view(self.voters(), x))),
            pre.prs.conf == self.prs.conf,
            modeled_msg_type(x.msg_type),
            x.from == self.r.id,
        ensures
            self.wire_ok(),
    {
        assert(self.log@.take(pre.log@.len() as int) =~= pre.log@);
        assert forall|i: int| 0 <= i < self.msgs@.len() implies self.wire_msg_ok(#[trigger] self.msgs@[i]) by {
            let m = self.msgs@[i];
            if i < pre.msgs@.len() {
                assert(m == pre.msgs@[i]);
                assert(pre.wire_msg_ok(m));
                if modeled_msg_type(m.msg_type) {
                    assert(pre.wire_recorded(m));
                    let (k, d) = choose|k: int, d: int| 0 <= k < pre.log@.len()
                        && pre.log@[k] == GEntry::Send(d, msg_view(pre.voters(), m))
                        && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(pre.voters(), m.to));
                    assert(self.log@.take(pre.log@.len() as int)[k] == pre.log@[k]);
                    assert(self.log@[k] == GEntry::Send(d, msg_view(self.voters(), m)));
                }
            } else {
                assert(m == x);
                assert(self.log@[self.log@.len() - 1] == GEntry::Send(rank(self.voters(), m.to), msg_view(self.voters(), m)));
            }
        }
    }

    /// `wire_ok` after one wire push that copies a `Send` already in the log
    /// (rule E1: the RequestVote broadcast, one semantic send).
    pub proof fn lemma_wire_ok_copy(&self, pre: Raft<T>, x: Message)
        requires
            pre.wire_ok(),
            pre.r.id == self.r.id,
            pre.log@ == self.log@,
            pre.prs.conf == self.prs.conf,
            self.msgs@ == pre.msgs@.push(x),
            modeled_msg_type(x.msg_type),
            x.from == self.r.id,
            self.wire_recorded(x),
        ensures
            self.wire_ok(),
    {
        assert forall|i: int| 0 <= i < self.msgs@.len() implies self.wire_msg_ok(#[trigger] self.msgs@[i]) by {
            if i < pre.msgs@.len() {
                assert(self.msgs@[i] == pre.msgs@[i]);
                assert(pre.wire_msg_ok(pre.msgs@[i]));
            } else { assert(self.msgs@[i] == x); }
        }
    }

    /// [A7-1] `wire_ok` after one wire push of an unmodeled type: E1 asks
    /// nothing of it (zero semantic sends), the log need not move.
    pub proof fn lemma_wire_ok_unmodeled(&self, pre: Raft<T>, x: Message)
        requires
            pre.wire_ok(),
            pre.r.id == self.r.id,
            pre.log@ == self.log@,
            pre.prs.conf == self.prs.conf,
            self.msgs@ == pre.msgs@.push(x),
            !modeled_msg_type(x.msg_type),
        ensures
            self.wire_ok(),
    {
        assert forall|i: int| 0 <= i < self.msgs@.len() implies self.wire_msg_ok(#[trigger] self.msgs@[i]) by {
            if i < pre.msgs@.len() {
                assert(self.msgs@[i] == pre.msgs@[i]);
                assert(pre.wire_msg_ok(pre.msgs@[i]));
            } else { assert(self.msgs@[i] == x); }
        }
    }

    /// The match view after a follower's matched position rises to `n > 0`.
    pub proof fn lemma_match_view_update(pre: &Raft<T>, post: &Raft<T>, id: u64, n: u64)
        requires
            post.r.id == pre.r.id,
            id != pre.r.id,
            pre.prs.progress@.contains_key(id),
            post.prs.progress@ == pre.prs.progress@.insert(id, post.prs.progress@[id]),
            post.prs.progress@[id].matched == n,
            n > 0,
            post.prs.conf == pre.prs.conf,
            pre.prs.progress@.dom() == pre.voters(),
        ensures
            post.match_view() == pre.match_view().insert(rank(pre.voters(), id) as u64, n),
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        let voters = pre.voters();
        assert(post.prs.progress@.dom() =~= pre.prs.progress@.dom());
        assert(post.match_ids() =~= pre.match_ids().insert(id));
        let f = rank_key(voters);
        let g = unrank_key(voters);
        lemma_rank_key(voters, id);
        assert forall|k: u64| #[trigger] post.match_view().dom().contains(k) implies
            post.match_view()[k] == pre.match_view().insert(f(id), n)[k] by {
            let x = g(k);
            assert(post.match_ids().contains(x));
            if x == id {
                assert(k == f(id));
            } else {
                assert(pre.match_ids().contains(x));
                assert(pre.match_view().dom().contains(k));
            }
        }
        assert(post.match_view() =~= pre.match_view().insert(f(id), n));
    }

    /// The spec's replication count from the tracker's quorum witness: a
    /// set of voters whose matched position reaches `idx` (the leader itself
    /// counts regardless) is a lower bound on `replicator_count`.
    pub proof fn lemma_replicator_count(&self, w: Set<u64>, idx: int)
        requires
            self.gate_base(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            idx > 0,
            w.subset_of(self.voters()),
            w.len() >= self.voters().len() / 2 + 1,
            forall|v: u64| #[trigger] w.contains(v) ==> self.prs.progress@.contains_key(v) && self.prs.progress@[v].matched >= idx,
        ensures
            replicator_count(self.state_view(), self.c@, idx) >= self.c@.quorum_size,
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        broadcast use vstd::set::Set::lemma_map_by_contains;
        let s = self.state_view();
        let c = self.c@;
        let voters = self.voters();
        let wi = idx_view(voters, w);
        lemma_idx_view_len(voters, w);
        let counted = c.servers.filter(|v: int|
            v == c.my_id
            || (s.match_index.contains_key(v as u64)
                && s.match_index[v as u64] as int >= idx)
        );
        vstd::set_lib::lemma_int_range(0, voters.len() as int);
        assert(wi.subset_of(counted)) by {
            assert forall|x: int| wi.contains(x) implies counted.contains(x) by {
                let v = choose|v: u64| #[trigger] w.contains(v) && x == rank(voters, v);
                lemma_rank_bounds(voters, v);
                if v != self.r.id {
                    assert(self.match_ids().contains(v));
                    lemma_rank_key(voters, v);
                    assert(self.match_view().dom().contains(rank_key(voters)(v)));
                    assert(self.match_view()[rank_key(voters)(v)] == self.prs.progress@[v].matched);
                }
            }
        }
        vstd::set_lib::lemma_len_subset(wi, counted);
    }

    /// The follower's answer to an append at its term closes the action the
    /// label names: `RaftLog::maybe_append`'s functional contract, read on α,
    /// is exactly LFollowerAppendEntries (accept) or LRejectAppendEntries.
    pub proof fn lemma_follower_append_action(
        &self, s0: LState, rl0: crate::ports::raftrs::raft_log::RaftLog<T>, m: Message,
        accepted: bool, label: ActionLabel, sent: Seq<LRaftMessage>,
    )
        requires
            rl0.wf(), rl0.uncompacted(), rl0.spec_last_index() >= 0,
            self.r.raft_log.wf(),
            s0.log == rl0.log_view(),
            s0.commit_index == rl0.committed as int,
            s0.current_term == m.term as int,
            s0.role is Follower,
            self.c@.my_id == rank(self.voters(), self.r.id),
            m.msg_type == MessageType::MsgAppend,
            crate::ports::raftrs::raft::append_msg_wf(m), m.entries@.len() <= 1,
            m.index > 0 ==> m.log_term > 0,
            m.index == 0 ==> m.log_term == 0,
            m.index >= rl0.committed,
            // maybe_append's answer, and its contract instantiated at rl0 -> self.r.raft_log
            accepted == rl0.spec_match_term(m.index as int, m.log_term as int),
            !accepted ==> self.r.raft_log == rl0,
            accepted ==> ({
                let ents = m.entries@;
                let lni = m.index + ents.len();
                let to_commit = if m.commit < lni { m.commit as int } else { lni };
                exists|conflict: int| #[trigger] append_conflict(rl0, self.r.raft_log, m, conflict)
                    && self.r.raft_log.committed == (if to_commit > rl0.committed { to_commit } else { rl0.committed as int })
            }),
            replay(self.log@) == (if accepted {
                LState { log: self.r.raft_log.log_view(), commit_index: self.r.raft_log.committed as int, ..s0 }
            } else { s0 }),
            // [A7] an accepted entry-less append at prev 0 answers with index 0, which
            // reads as a refusal at 0 (msg_view): LRejectAppendEntries's fourth guard
            label == (if accepted && m.index + m.entries@.len() > 0 {
                ActionLabel::FollowerAppendEntries {
                    ae_term: m.term as int, ae_leader: rank(self.voters(), m.from), ae_prev_index: m.index as int,
                    ae_prev_term: m.log_term as int, ae_entry_term: msg_view(self.voters(), m)->AppendEntries_entry_term,
                    ae_value: msg_view(self.voters(), m)->AppendEntries_value, ae_has_entry: m.entries@.len() > 0,
                    ae_leader_commit: m.commit as int,
                }
            } else {
                ActionLabel::RejectAppendEntries {
                    ae_term: m.term as int, ae_prev_index: m.index as int,
                    ae_prev_term: m.log_term as int, ae_has_entry: m.entries@.len() > 0,
                }
            }),
            sent == seq![LRaftMessage::AppendResponse {
                term: m.term as int, success: accepted && m.index + m.entries@.len() > 0,
                match_index: if accepted { m.index + m.entries@.len() } else { 0int },
                follower: self.c@.my_id,
            }],
        ensures
            action_holds(label, s0, replay(self.log@), self.c@, sent),
    {
        let idx = m.index as int;
        let lt = m.log_term as int;
        let ents = m.entries@;
        let last = rl0.spec_last_index();
        assert(s0.log.len() == last);
        let has_entry = ents.len() > 0;
        let et = msg_view(self.voters(), m)->AppendEntries_entry_term;
        let ev = msg_view(self.voters(), m)->AppendEntries_value;
        if accepted && idx + ents.len() == 0 {
            // prev 0, no entry: the log and the commit index are what they were
            let conflict = choose|conflict: int| #[trigger] append_conflict(rl0, self.r.raft_log, m, conflict);
            assert(conflict == 0);
            assert(self.r.raft_log.log_view() == s0.log);
            assert(self.r.raft_log.committed == rl0.committed);
            assert(replay(self.log@) == s0);
            assert(LRejectAppendEntries(s0, replay(self.log@), self.c@, m.term as int, idx, lt, has_entry, sent));
        } else if accepted {
            let conflict = choose|conflict: int| #[trigger] append_conflict(rl0, self.r.raft_log, m, conflict);
            let lni = idx + ents.len();
            // prev_log_ok
            if idx > 0 {
                assert(1 <= idx <= last);
                assert(s0.log[idx - 1].term == rl0.spec_term_at(idx));
            }
            // the log after
            let e = LLogEntry { term: et, value: ev };
            if !has_entry {
                assert(conflict == 0);
                assert(self.r.raft_log.log_view() == s0.log);
            } else {
                assert(ents[0].index == idx + 1);
                assert(et == ents[0].term as int);
                assert(ev == value_view(ents[0].data@));
                if idx == last {
                    assert(conflict != 0) by {
                        if conflict == 0 {
                            assert(rl0.spec_match_term(idx + 1, ents[0].term as int));
                        }
                    }
                    assert(conflict == idx + 1);
                    assert(self.r.raft_log.log_view() =~= s0.log.push(e)) by {
                        assert(s0.log.take(idx) =~= s0.log);
                        assert(ents_view(ents.skip(0)) =~= seq![e]);
                    }
                } else if s0.log[idx].term == et {
                    assert(conflict == 0) by {
                        if conflict != 0 {
                            assert(conflict == idx + 1);
                            assert(!rl0.spec_match_term(conflict, ents[0].term as int));
                            assert(rl0.spec_term_at(idx + 1) == s0.log[idx].term);
                        }
                    }
                    assert(self.r.raft_log.log_view() == s0.log);
                } else {
                    assert(conflict != 0) by {
                        if conflict == 0 {
                            assert(rl0.spec_match_term(idx + 1, ents[0].term as int));
                            assert(rl0.spec_term_at(idx + 1) == s0.log[idx].term);
                        }
                    }
                    assert(conflict == idx + 1);
                    assert(idx >= rl0.committed);
                    assert(self.r.raft_log.log_view() =~= s0.log.take(idx).push(e)) by {
                        assert(ents_view(ents.skip(0)) =~= seq![e]);
                    }
                }
            }
            assert(ae_log_after(s0, idx, et, ev, has_entry) == self.r.raft_log.log_view());
            assert(ae_commit_after(s0, m.commit as int, lni) == self.r.raft_log.committed as int);
            assert(step_down_if_needed(s0, m.term as int) == s0);
            assert(LFollowerAppendEntries(s0, replay(self.log@), self.c@, m.term as int, rank(self.voters(), m.from), idx, lt,
                et, ev, has_entry, m.commit as int, sent));
        } else {
            assert(!rl0.spec_match_term(idx, lt));
            assert(idx != 0);
            if 1 <= idx <= last {
                assert(s0.log[idx - 1].term == rl0.spec_term_at(idx));
                assert(!prev_log_ok(s0, idx, lt));
            } else {
                assert(idx > last);
                assert(!prev_log_ok(s0, idx, lt));
            }
            assert(LRejectAppendEntries(s0, replay(self.log@), self.c@, m.term as int, idx, lt, has_entry, sent));
        }
    }

    /// Ends a message group that turned out to be a no-op: if the log is
    /// exactly `l0` plus a dangling opener, the opener is rolled back
    /// (the message was ignored); a closed log is left as it is.
    pub fn settle(&mut self, Ghost(l0): Ghost<Seq<GEntry>>)
        requires
            log_inv(l0, old(self).c@),
            log_wf(l0),
            routed(l0),
            fully_closed(l0),
            dangling_opener(old(self).log@, l0) || fully_closed(old(self).log@),
            old(self).inv_mid(),
        ensures
            self.inv(),
            ghost_frame(old(self), self),
            replay(self.log@) == replay(old(self).log@),
            self.log@ == old(self).log@ || self.log@ == l0,
    {
        let ghost l = self.log@;
        self.log = Ghost(if dangling_opener(l, l0) { l0 } else { l });
        proof {
            if dangling_opener(l, l0) {
                crate::protocol::Raft::ghost_log::lemma_replay_push_passive(l0, l.last());
                assert(replay(l) == replay(l0));
                assert(l.take(l0.len() as int) =~= l0);
                self.lemma_wire_ok_prefix(l0, l, self.msgs@, self.r.id);
            }
        }
    }

    /// `wire_ok`'s send witnesses survive when the log only lost a trailing
    /// opener (or, read the other way, grew).
    pub proof fn lemma_wire_ok_prefix(&self, short: Seq<GEntry>, long: Seq<GEntry>, msgs: Seq<Message>, id: u64)
        requires
            short.len() <= long.len(),
            long.take(short.len() as int) == short,
            is_opener(long.last()) || short == long,
            long.len() == short.len() + 1 || short == long,
            forall|i: int| 0 <= i < msgs.len() ==> self.wire_msg_ok_in(long, #[trigger] msgs[i]),
        ensures
            forall|i: int| 0 <= i < msgs.len() ==> self.wire_msg_ok_in(short, #[trigger] msgs[i]),
    {
        assert forall|i: int| 0 <= i < msgs.len() implies self.wire_msg_ok_in(short, #[trigger] msgs[i]) by {
            let m = msgs[i];
            if modeled_msg_type(m.msg_type) {
                let (k, d) = choose|k: int, d: int| 0 <= k < long.len()
                    && long[k] == GEntry::Send(d, msg_view(self.voters(), m))
                    && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(self.voters(), m.to));
                assert(k < short.len());
                assert(short[k] == long[k]);
            }
        }
    }

    /// Emission (rule E1) for the leader's own sends: every message queued
    /// since `n0` is one `LSendAppendEntries` segment of its own, opened by a
    /// Tick. Used right after a `RaftCore` sender returns.
    pub fn ghost_emit(&mut self, Ghost(pre): Ghost<Raft<T>>)
        requires
            old(self).inv_but_wire(),
            old(self).r.state == StateRole::Leader,
            pre.wire_ok(),
            pre.log@ == old(self).log@,
            pre.r.id == old(self).r.id,
            pre.prs.conf == old(self).prs.conf,
            old(self).msgs@.len() >= pre.msgs@.len(),
            old(self).msgs@.take(pre.msgs@.len() as int) == pre.msgs@,
            forall|i: int| pre.msgs@.len() <= i < old(self).msgs@.len() ==> old(self).leader_send_ok(#[trigger] old(self).msgs@[i]),
        ensures
            self.inv(),
            ghost_frame(old(self), self),
            replay(self.log@) == replay(old(self).log@),
    {
        let ghost l = self.log@;
        let ghost ms = self.msgs@;
        let ghost n0 = pre.msgs@.len() as int;
        let ghost voters = self.voters();
        self.log = Ghost(emit_log(voters, l, ms, n0, ms.len() as int));
        proof {
            self.lemma_emit(l, ms, n0, ms.len() as int);
            let e = self.log@;
            assert forall|i: int| 0 <= i < ms.len() implies self.wire_msg_ok(#[trigger] ms[i]) by {
                let m = ms[i];
                if i < n0 && modeled_msg_type(m.msg_type) {
                    assert(ms.take(n0)[i] == ms[i]);
                    assert(pre.msgs@[i] == m);
                    assert(pre.wire_msg_ok(m));
                    assert(pre.wire_recorded(m));
                    let (k, d) = choose|k: int, d: int| 0 <= k < l.len()
                        && l[k] == GEntry::Send(d, msg_view(voters, m))
                        && ((m.msg_type == MessageType::MsgRequestVote || m.msg_type == MessageType::MsgRequestPreVote) || d == rank(voters, m.to));
                    assert(e.take(l.len() as int)[k] == l[k]);
                    assert(e[k] == GEntry::Send(d, msg_view(voters, m)));
                } else {
                    let k = choose|k: int| 0 <= k < e.len() && e[k] == GEntry::Send(rank(voters, m.to), msg_view(voters, m));
                }
            }
        }
    }

    /// The induction behind `ghost_emit`.
    pub proof fn lemma_emit(&self, l: Seq<GEntry>, ms: Seq<Message>, lo: int, hi: int)
        requires
            self.wf(), self.gate(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            replay(l) == self.state_view(),
            log_inv(l, self.c@), log_wf(l), routed(l), fully_closed(l),
            0 <= lo <= hi <= ms.len(),
            forall|i: int| lo <= i < hi ==> self.leader_send_ok(#[trigger] ms[i]),
        ensures
            log_inv(emit_log(self.voters(), l, ms, lo, hi), self.c@),
            log_wf(emit_log(self.voters(), l, ms, lo, hi)),
            routed(emit_log(self.voters(), l, ms, lo, hi)),
            fully_closed(emit_log(self.voters(), l, ms, lo, hi)),
            replay(emit_log(self.voters(), l, ms, lo, hi)) == replay(l),
            emit_log(self.voters(), l, ms, lo, hi).len() >= l.len(),
            emit_log(self.voters(), l, ms, lo, hi).take(l.len() as int) == l,
            forall|i: int| lo <= i < hi ==> exists|k: int| 0 <= k < emit_log(self.voters(), l, ms, lo, hi).len()
                && emit_log(self.voters(), l, ms, lo, hi)[k]
                    == GEntry::Send(rank(self.voters(), (#[trigger] ms[i]).to), msg_view(self.voters(), ms[i])),
        decreases hi - lo,
    {
        let voters = self.voters();
        if lo < hi {
            self.lemma_emit(l, ms, lo, hi - 1);
            let e0 = emit_log(voters, l, ms, lo, hi - 1);
            let m = ms[hi - 1];
            let dst = rank(voters, m.to);
            let e1 = e0.push(GEntry::Tick);
            lemma_seg_open(e0, GEntry::Tick, self.c@);
            lemma_routed_push_non_close(e0, GEntry::Tick);
            let e2 = e1.push(GEntry::Send(dst, msg_view(voters, m)));
            lemma_seg_send(e1, dst, msg_view(voters, m), self.c@);
            lemma_routed_push_non_close(e1, GEntry::Send(dst, msg_view(voters, m)));
            self.lemma_leader_send_action(m);
            // the one send of the segment goes to the label's follower
            assert(seg_dsts_ok(e2, send_label(voters, m))) by {
                assert(e2.drop_last() =~= e1);
                assert(e1.drop_last() =~= e0);
                assert(last_boundary(e2) == e0.len());
                assert forall|t: int| last_boundary(e2) <= t < e2.len() && (#[trigger] e2[t]) is Send implies
                    dst_ok(send_label(voters, m), group_trigger(e2, e2.len() as int), e2[t]->Send_0) by {
                    if t == e0.len() { assert(e2[t] == GEntry::Tick); }
                    else { assert(t == e0.len() + 1); }
                }
            }
            lemma_seg_close(e2, send_label(voters, m), self.c@);
            lemma_routed_push_close(e2, send_label(voters, m));
            let e3 = e2.push(GEntry::Close(send_label(voters, m)));
            assert(e3 == emit_log(voters, l, ms, lo, hi));
            assert(e3.take(l.len() as int) =~= l);
            assert(e3[e2.len() - 1] == GEntry::Send(dst, msg_view(voters, m)));
            assert forall|i: int| lo <= i < hi implies exists|k: int| 0 <= k < e3.len()
                && e3[k] == GEntry::Send(rank(voters, (#[trigger] ms[i]).to), msg_view(voters, ms[i])) by {
                if i < hi - 1 {
                    let k = choose|k: int| 0 <= k < e0.len() && e0[k] == GEntry::Send(rank(voters, ms[i].to), msg_view(voters, ms[i]));
                    assert(e3[k] == e0[k]);
                } else {
                    assert(e3[e2.len() - 1] == GEntry::Send(rank(voters, ms[i].to), msg_view(voters, ms[i])));
                }
            }
        } else {
            assert(l.take(l.len() as int) =~= l);
        }
    }

    /// A message `leader_send_ok` admits closes `LSendAppendEntries` on the
    /// state view, with itself as the one sent packet and no state change.
    pub proof fn lemma_leader_send_action(&self, m: Message)
        requires
            self.wf(), self.gate(), self.c_bound(), self.role_inv(),
            self.r.state == StateRole::Leader,
            self.leader_send_ok(m),
        ensures
            action_holds(send_label(self.voters(), m), self.state_view(), self.state_view(), self.c@, seq![msg_view(self.voters(), m)]),
    {
        let s = self.state_view();
        let c = self.c@;
        let rl = self.r.raft_log;
        let voters = self.voters();
        lemma_rank_bounds(voters, m.to);
        vstd::set_lib::lemma_int_range(0, voters.len() as int);
        assert(c.servers.contains(rank(voters, m.to)));
        assert(s.log.len() == rl.spec_last_index());
        if self.r.append_send_ok(m, m.to) {
            assert(m.index > 0 ==> s.log[m.index - 1].term == rl.spec_term_at(m.index as int));
            if m.entries@.len() == 1 {
                assert(s.log[m.index as int].term == rl.spec_term_at(m.index + 1));
                assert(s.log[m.index as int].value == value_view(rl.spec_data_at(m.index + 1)));
            }
            assert(ae_payload_ok(s, send_label(voters, m)->SendAppendEntries_entry_term,
                send_label(voters, m)->SendAppendEntries_entry_value, m.index as int, m.log_term as int,
                m.entries@.len() > 0));
            if m.entries@.len() == 0 && m.index == 0 {
                assert(rl.spec_last_index() == 0);
                assert(m.commit == 0);
            }
        } else {
            let matched = self.prs.progress@[m.to].matched;
            if m.commit > 0 {
                broadcast use vstd::set::Set::lemma_map_by_contains;
                assert(matched > 0);
                assert(self.match_ids().contains(m.to));
                lemma_rank_key(voters, m.to);
                assert(self.match_view().dom().contains(rank_key(voters)(m.to)));
                assert(self.match_view()[rank_key(voters)(m.to)] == matched);
                assert(s.match_index == self.match_view());
            }
        }
        assert(seq![msg_view(voters, m)] =~= seq![LRaftMessage::AppendEntries {
            term: s.current_term,
            leader: c.my_id,
            prev_index: m.index as int,
            prev_term: m.log_term as int,
            entry_term: send_label(voters, m)->SendAppendEntries_entry_term,
            value: send_label(voters, m)->SendAppendEntries_entry_value,
            has_entry: m.entries@.len() > 0,
            leader_commit: m.commit as int,
        }]);
    }

    /// A fully closed log is at a boundary.
    pub proof fn lemma_closed_at_boundary(&self)
        requires fully_closed(self.log@),
        ensures self.at_boundary(),
    {
        crate::protocol::Raft::ghost_log::lemma_fully_closed_props(self.log@);
        assert(self.log@.take(self.log@.len() as int) =~= self.log@);
    }

    /// The vote grant, on α: the free vote and the up-to-date log make
    /// LGrantVote hold for the state after the vote is recorded.
    pub proof fn lemma_grant_vote(&self, s_mid: LState, m: Message, pre_vote: u64, sent: Seq<LRaftMessage>)
        requires
            self.r.raft_log.uncompacted(), self.r.raft_log.spec_last_index() >= 0,
            self.c@.my_id == rank(self.voters(), self.r.id),
            s_mid.log == self.r.raft_log.log_view(),
            s_mid.current_term == m.term as int,
            s_mid.has_voted == (pre_vote != 0),
            s_mid.voted_for == (if pre_vote == 0 { 0int } else { rank(self.voters(), pre_vote) }),
            pre_vote == m.from || pre_vote == 0,
            m.from != 0,
            ({
                let last = self.r.raft_log.spec_last_index();
                let my_last_term: int = if last == 0 { 0int } else { self.r.raft_log.spec_term_at(last) };
                m.log_term as int > my_last_term || (m.log_term as int == my_last_term && m.index as int >= last)
            }),
            replay(self.log@) == (LState {
                role: LServerRole::Follower, has_voted: true, voted_for: rank(self.voters(), m.from), ..s_mid
            }),
            sent == seq![LRaftMessage::VoteResponse {
                term: m.term as int, granted: true, voter: self.c@.my_id, commit: 0int, commit_term: 0int,
            }],
        ensures
            action_holds(ActionLabel::GrantVote {
                candidate_term: m.term as int, candidate_last_log_term: m.log_term as int,
                candidate_last_log_index: m.index as int, candidate_id: rank(self.voters(), m.from),
            }, s_mid, replay(self.log@), self.c@, sent),
    {
        let last = self.r.raft_log.spec_last_index();
        assert(s_mid.log.len() == last);
        if last > 0 {
            assert(s_mid.log[last - 1].term == self.r.raft_log.spec_term_at(last));
        }
        assert(candidate_log_ok(s_mid, m.log_term as int, m.index as int));
        assert(LGrantVote(s_mid, replay(self.log@), self.c@, m.term as int, m.log_term as int,
            m.index as int, rank(self.voters(), m.from), sent));
    }

    /// The vote refusal, on α: unguarded, the refusal carries the commit position.
    pub proof fn lemma_reject_vote(&self, s_mid: LState, m: Message, commit: u64, commit_term: u64, sent: Seq<LRaftMessage>)
        requires
            self.r.raft_log.uncompacted(), self.r.raft_log.spec_last_index() >= 0,
            self.c@.my_id == rank(self.voters(), self.r.id),
            s_mid.log == self.r.raft_log.log_view(),
            s_mid.commit_index == self.r.raft_log.committed as int,
            s_mid.current_term == self.r.term as int,
            self.r.raft_log.committed <= self.r.raft_log.spec_last_index(),
            commit == self.r.raft_log.committed,
            commit_term as int == (if self.r.raft_log.committed == 0 { 0int } else { self.r.raft_log.spec_term_at(self.r.raft_log.committed as int) }),
            replay(self.log@) == s_mid,
            sent == seq![LRaftMessage::VoteResponse {
                term: self.r.term as int, granted: false, voter: self.c@.my_id,
                commit: commit as int, commit_term: commit_term as int,
            }],
        ensures
            action_holds(ActionLabel::RejectVote {
                candidate_term: m.term as int, candidate_last_log_term: m.log_term as int,
                candidate_last_log_index: m.index as int, candidate_id: rank(self.voters(), m.from),
            }, s_mid, replay(self.log@), self.c@, sent),
    {
        if s_mid.commit_index > 0 {
            assert(s_mid.log[s_mid.commit_index - 1].term == self.r.raft_log.spec_term_at(self.r.raft_log.committed as int));
        }
        assert(LRejectVote(s_mid, replay(self.log@), self.c@, m.term as int, m.log_term as int,
            m.index as int, rank(self.voters(), m.from), sent));
    }

    // -----------------------------------------------------------
    // Alpha bridges for the election group
    // -----------------------------------------------------------

    /// `is_up_to_date` decides the spec's `candidate_log_ok` on the view.
    pub proof fn lemma_candidate_log_ok(&self, last_index: u64, term: u64)
        requires
            self.r.raft_log.uncompacted(),
            self.r.raft_log.spec_last_index() >= 0,
        ensures
            candidate_log_ok(self.state_view(), term as int, last_index as int) == ({
                let last = self.r.raft_log.spec_last_index();
                let my_last_term: int = if last == 0 { 0int } else { self.r.raft_log.spec_term_at(last) };
                term as int > my_last_term || (term as int == my_last_term && last_index as int >= last)
            }),
    {
        let s = self.state_view();
        let last = self.r.raft_log.spec_last_index();
        assert(s.log.len() == last);
        if last > 0 {
            assert(s.log[last - 1].term == self.r.raft_log.spec_term_at(last));
        }
    }

    /// A recorded grant from a new voter adds it to the vote view; a
    /// recorded refusal, or a repeated vote, leaves the view alone.
    pub proof fn lemma_votes_view_record(pre: &Raft<T>, post: &Raft<T>, id: u64, vote: bool)
        requires
            post.prs.votes@ == (if pre.prs.votes@.contains_key(id) { pre.prs.votes@ } else { pre.prs.votes@.insert(id, vote) }),
            post.prs.conf == pre.prs.conf,
        ensures
            (!pre.prs.votes@.contains_key(id) && vote) ==> post.votes_view() == pre.votes_view().insert(rank(pre.voters(), id)),
            (pre.prs.votes@.contains_key(id) || !vote) ==> post.votes_view() == pre.votes_view(),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        let voters = pre.voters();
        let g0 = pre.prs.votes@.dom().filter(|i: u64| pre.prs.votes@[i]);
        let g1 = post.prs.votes@.dom().filter(|i: u64| post.prs.votes@[i]);
        if !pre.prs.votes@.contains_key(id) && vote {
            assert(g1 =~= g0.insert(id));
            lemma_idx_view_insert(voters, g0, id);
        } else {
            assert(g1 =~= g0);
        }
    }

    /// An empty vote map has an empty vote view.
    pub proof fn lemma_votes_view_empty(&self)
        requires self.prs.votes@ == Map::<u64, bool>::empty(),
        ensures self.votes_view() == Set::<int>::empty(),
    {
        broadcast use vstd::set::Set::lemma_map_contains;
        assert(self.prs.votes@.dom().filter(|i: u64| self.prs.votes@[i]) =~= Set::<u64>::empty());
        assert(self.votes_view() =~= Set::<int>::empty());
    }

    /// A won tally means the vote view is a majority of the voters.
    pub proof fn lemma_votes_view_quorum(&self)
        requires
            self.gate_base(),
            self.c_bound(),
            crate::ports::raftrs::ProgressTracker::won_spec(self.voters(), self.prs.votes@),
            self.voters().contains(self.r.id),
        ensures
            self.votes_view().len() >= self.c@.quorum_size,
    {
        broadcast use vstd::set::Set::lemma_map_by_contains;
        broadcast use vstd::set::Set::lemma_map_contains;
        let voters = self.voters();
        let votes = self.prs.votes@;
        let granted = votes.dom().filter(|i: u64| votes[i]);
        assert(voters.len() > 0) by {
            if voters.len() == 0 { voters.lemma_len0_is_empty(); }
        }
        assert(voters.filter(|id: u64| votes.contains_key(id) && votes[id]) =~= granted);
        lemma_idx_view_len(voters, granted);
    }

    // -----------------------------------------------------------
    // Base case: LInit
    // -----------------------------------------------------------

    /// A fresh node with an empty ghost log is coupled: the empty log
    /// replays to `init_state`, which is the view of a term-0 follower
    /// with an empty log, no vote, commit 0 and empty shadows.
    pub proof fn lemma_init_coupled(&self)
        requires
            self.log@ == Seq::<GEntry>::empty(),
            self.r.term == 0,
            self.r.vote == 0,
            self.r.state == StateRole::Follower,
            self.r.raft_log.spec_last_index() == 0,
            self.r.raft_log.committed == 0,
            self.votes_g@ == Set::<int>::empty(),
            self.match_g@ == Map::<u64, u64>::empty(),
            self.next_g@ == Map::<u64, u64>::empty(),
        ensures
            self.coupled(),
            log_inv(self.log@, self.c@),
            fully_closed(self.log@),
            log_wf(self.log@),
            routed(self.log@),
    {
        assert(self.r.raft_log.log_view() =~= Seq::<LLogEntry>::empty());
        assert(replay(self.log@) == init_state());
        assert(self.state_view() == init_state());
        lemma_empty_log_refines(self.c@);
        lemma_routed_empty();
    }
}

} // verus!
