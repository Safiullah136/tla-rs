//! G2 / level-2 experiment: an impl-shaped Raft node with a ghost log.
//!
//! Level 1 (G2): the `step -> become_follower -> reset` chain -- three
//! layers all mutate protocol state, only the top layer knows where the
//! action boundaries are; one incoming RequestVote closes 0, 1 or 2 atomic
//! actions, matching the four decompositions of the hand-written oracle
//! `lemma_handle_request_vote_refines` (raft_refinement.rs).
//!
//! Level 2 (LNext into the verified region): `next()` is the event-loop
//! entry -- message dispatch, timer-driven Timeout, client requests. The
//! decision "which action fires when" carries `inv()` itself instead of
//! living outside the verification boundary (where tla-rs keeps it today:
//! LNext is in skip_functions for all ten protocols).
//!
//! Contract-① discipline used here (see ghost_log.rs `wf`):
//! - handlers receive and return a fully closed log; no-op paths roll
//!   their group opener back instead of leaving it dangling;
//! - group openers (Recv/Tick) are pushed only at boundaries;
//! - every Close is bound to its group's trigger (label_compatible), so
//!   action parameters are witnesses, not fabrications.
//!
//! Known experiment simplifications (documented gaps, not silent ones):
//! - the "wire send" is the return value; the ghost `Send` entry carries
//!   the spec-level message (contract ② instrumentation is out of scope);
//! - rejected AppendEntries are silently dropped: the 11-branch atomic
//!   spec has NO reject-response action (the composite spec added those
//!   sends) -- a spec-review finding: restoring the atomic spec will
//!   require adding a reject action, mirroring raft.tla's
//!   AppendEntriesResponse with success=FALSE.

use vstd::prelude::*;
use std::collections::HashMap;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::ghost_log::*;

verus! {

pub enum ExpRole {
    Follower,
    Candidate,
    Leader,
}

fn vec_contains(v: &Vec<u64>, x: u64) -> (b: bool)
    ensures
        b == v@.contains(x),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            forall|k: int| 0 <= k < i ==> v@[k] != x,
        decreases v@.len() - i,
    {
        if v[i] == x {
            proof {
                assert(v@[i as int] == x);
            }
            return true;
        }
        i += 1;
    }
    proof {
        if v@.contains(x) {
            let k = choose|k: int| 0 <= k < v@.len() && v@[k] == x;
            assert(false);
        }
    }
    false
}

impl ExpRole {
    pub open spec fn view(self) -> LServerRole {
        match self {
            ExpRole::Follower => LServerRole::Follower,
            ExpRole::Candidate => LServerRole::Candidate,
            ExpRole::Leader => LServerRole::Leader,
        }
    }
}

/// A concrete raft-log entry (term, command value).
pub struct ExpLogEntry {
    pub term: u64,
    pub value: u64,
}

/// Abstraction of the concrete raft log.
pub open spec fn log_view(v: Seq<ExpLogEntry>) -> Seq<LLogEntry> {
    v.map_values(|e: ExpLogEntry| LLogEntry { term: e.term as int, value: e.value as int })
}

/// Wire messages the experiment's event loop can receive.
pub enum ExpMsg {
    RequestVote { term: u64, candidate_id: u64, last_log_index: u64, last_log_term: u64 },
    VoteResponse {
        term: u64,
        granted: bool,
        voter: u64,
        voter_last_log_index: u64,
        voter_last_log_term: u64,
    },
    AppendEntries {
        term: u64,
        leader: u64,
        prev_index: u64,
        prev_term: u64,
        value: u64,
        has_entry: bool,
        leader_commit: u64,
    },
    AppendResponse { term: u64, success: bool, match_index: u64, follower: u64 },
}

/// Abstraction of the concrete vote-tracking vector: the set of voters.
pub open spec fn votes_view(v: Seq<u64>) -> Set<int>
    decreases v.len(),
{
    if v.len() == 0 {
        Set::<int>::empty()
    } else {
        votes_view(v.drop_last()).insert(v.last() as int)
    }
}

/// votes_view is finite and contains exactly the vector's elements.
pub proof fn lemma_votes_view(v: Seq<u64>)
    ensures
        votes_view(v).finite(),
        forall|x: u64| #![auto] votes_view(v).contains(x as int) == v.contains(x),
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_votes_view(v.drop_last());
        assert forall|x: u64| #![auto] votes_view(v).contains(x as int) == v.contains(x) by {
            if v.drop_last().contains(x) {
                let i = choose|i: int| 0 <= i < v.drop_last().len() && v.drop_last()[i] == x;
                assert(v[i] == x);
            }
            if votes_view(v).contains(x as int) {
                if x == v.last() {
                    assert(v[v.len() - 1] == x);
                }
            }
            if v.contains(x) {
                let i = choose|i: int| 0 <= i < v.len() && v[i] == x;
                if i < v.len() - 1 {
                    assert(v.drop_last()[i] == x);
                } else {
                    assert(x == v.last());
                }
            }
        }
    }
}

/// The cardinality discharge for quorum guards: a duplicate-free vote
/// vector abstracts to a set of exactly its length.
pub proof fn lemma_votes_view_len(v: Seq<u64>)
    requires
        v.no_duplicates(),
    ensures
        votes_view(v).finite(),
        votes_view(v).len() == v.len(),
    decreases v.len(),
{
    lemma_votes_view(v);
    if v.len() > 0 {
        let dl = v.drop_last();
        assert(dl.no_duplicates());
        lemma_votes_view_len(dl);
        lemma_votes_view(dl);
        // The last element is fresh, so the insert grows the set by one.
        assert(!dl.contains(v.last()));
        assert(!votes_view(dl).contains(v.last() as int));
    }
}

/// votes_view holds u64 images only: every member comes from an element.
pub proof fn lemma_votes_view_full(v: Seq<u64>)
    ensures
        forall|y: int| #[trigger] votes_view(v).contains(y)
            ==> exists|x: u64| y == x as int && v.contains(x),
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_votes_view_full(v.drop_last());
        assert forall|y: int| #[trigger] votes_view(v).contains(y)
            implies exists|x: u64| y == x as int && v.contains(x)
        by {
            if y == v.last() as int {
                assert(v[v.len() - 1] == v.last());
                assert(v.contains(v.last()));
            } else {
                assert(votes_view(v)
                    == votes_view(v.drop_last()).insert(v.last() as int));
                assert(votes_view(v.drop_last()).contains(y));
                assert(exists|x: u64| y == x as int && v.drop_last().contains(x));
                let x = choose|x: u64| y == x as int && v.drop_last().contains(x);
                let i = choose|i: int|
                    0 <= i < v.drop_last().len() && v.drop_last()[i] == x;
                assert(v.drop_last()[i] == v[i]);
                assert(v[i] == x);
                assert(v.contains(x));
            }
        }
    }
}

// ---------------------------------------------------------------
// The AdvanceCommitIndex quorum guard: closure-free counting
// machinery bridged to the spec's replicator_count filter.
// ---------------------------------------------------------------

/// Does peer `x` count as having replicated up to `idx`?
pub open spec fn repl_match(my: u64, mi: Map<u64, u64>, idx: int, x: u64) -> bool {
    x == my || (mi.contains_key(x) && mi[x] as int >= idx)
}

/// The set of replicated peers, built recursively (no closures).
pub open spec fn repl_set(v: Seq<u64>, my: u64, mi: Map<u64, u64>, idx: int) -> Set<int>
    decreases v.len(),
{
    if v.len() == 0 {
        Set::<int>::empty()
    } else {
        let rest = repl_set(v.drop_last(), my, mi, idx);
        if repl_match(my, mi, idx, v.last()) {
            rest.insert(v.last() as int)
        } else {
            rest
        }
    }
}

/// What the counting loop computes.
pub open spec fn repl_seq_count(v: Seq<u64>, my: u64, mi: Map<u64, u64>, idx: int) -> int
    decreases v.len(),
{
    if v.len() == 0 {
        0int
    } else {
        repl_seq_count(v.drop_last(), my, mi, idx)
            + if repl_match(my, mi, idx, v.last()) { 1int } else { 0int }
    }
}

/// u64-level two-way characterization of repl_set, plus finiteness.
pub proof fn lemma_repl_set(v: Seq<u64>, my: u64, mi: Map<u64, u64>, idx: int)
    ensures
        repl_set(v, my, mi, idx).finite(),
        forall|x: u64| #![auto] repl_set(v, my, mi, idx).contains(x as int)
            == (v.contains(x) && repl_match(my, mi, idx, x)),
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_repl_set(v.drop_last(), my, mi, idx);
        assert forall|x: u64| #![auto] repl_set(v, my, mi, idx).contains(x as int)
            == (v.contains(x) && repl_match(my, mi, idx, x))
        by {
            if v.drop_last().contains(x) {
                let i = choose|i: int| 0 <= i < v.drop_last().len() && v.drop_last()[i] == x;
                assert(v[i] == x);
            }
            if repl_set(v, my, mi, idx).contains(x as int) {
                if repl_match(my, mi, idx, v.last()) && x == v.last() {
                    assert(v[v.len() - 1] == x);
                }
            }
            if v.contains(x) {
                let i = choose|i: int| 0 <= i < v.len() && v[i] == x;
                if i < v.len() - 1 {
                    assert(v.drop_last()[i] == x);
                } else {
                    assert(x == v.last());
                }
            }
        }
    }
}

/// repl_set holds u64 images only.
pub proof fn lemma_repl_set_full(v: Seq<u64>, my: u64, mi: Map<u64, u64>, idx: int)
    ensures
        forall|y: int| #[trigger] repl_set(v, my, mi, idx).contains(y)
            ==> exists|x: u64| #![auto] y == x as int && v.contains(x) && repl_match(my, mi, idx, x),
    decreases v.len(),
{
    if v.len() > 0 {
        lemma_repl_set_full(v.drop_last(), my, mi, idx);
        assert forall|y: int| #[trigger] repl_set(v, my, mi, idx).contains(y)
            implies exists|x: u64| #![auto] y == x as int && v.contains(x) && repl_match(my, mi, idx, x)
        by {
            if repl_match(my, mi, idx, v.last()) && y == v.last() as int {
                assert(v[v.len() - 1] == v.last());
                assert(v.contains(v.last()));
            } else {
                assert(repl_set(v.drop_last(), my, mi, idx).contains(y));
                assert(exists|x: u64| #![auto] y == x as int && v.drop_last().contains(x)
                    && repl_match(my, mi, idx, x));
                let x = choose|x: u64| #![auto] y == x as int && v.drop_last().contains(x)
                    && repl_match(my, mi, idx, x);
                let i = choose|i: int|
                    0 <= i < v.drop_last().len() && v.drop_last()[i] == x;
                assert(v.drop_last()[i] == v[i]);
                assert(v[i] == x);
                assert(v.contains(x));
            }
        }
    }
}

/// Duplicate-free counting: the set's cardinality is the loop's count.
pub proof fn lemma_repl_set_count(v: Seq<u64>, my: u64, mi: Map<u64, u64>, idx: int)
    requires
        v.no_duplicates(),
    ensures
        repl_set(v, my, mi, idx).len() == repl_seq_count(v, my, mi, idx),
    decreases v.len(),
{
    lemma_repl_set(v, my, mi, idx);
    if v.len() > 0 {
        let dl = v.drop_last();
        assert(dl.no_duplicates());
        lemma_repl_set_count(dl, my, mi, idx);
        lemma_repl_set(dl, my, mi, idx);
        if repl_match(my, mi, idx, v.last()) {
            // Freshness: the last element's image is not in the rest.
            assert(!dl.contains(v.last()));
            assert(!repl_set(dl, my, mi, idx).contains(v.last() as int));
        }
    }
}

/// The spec's filter set, named so it can be reasoned about. The closure
/// literal is identical to the one inside replicator_count, so Verus's
/// encoding identifies the two terms.
pub open spec fn replicator_set(s: LState, c: LConstants, idx: int) -> Set<int> {
    c.servers.filter(|v: int| v == c.my_id
        || (s.match_index.contains_key(v as u64) && s.match_index[v as u64] as int >= idx))
}

pub proof fn lemma_replicator_count_is_set(s: LState, c: LConstants, idx: int)
    ensures
        replicator_count(s, c, idx) == replicator_set(s, c, idx).len() as int,
{
}

/// The bridge: under the c_bound bindings, the spec's filter set IS the
/// closure-free concrete set.
pub proof fn lemma_replicator_set_concrete(
    s: LState, c: LConstants, idx: int, v: Seq<u64>, my: u64,
)
    requires
        c.servers == votes_view(v),
        c.my_id == my as int,
    ensures
        replicator_set(s, c, idx) == repl_set(v, my, s.match_index, idx),
{
    lemma_votes_view(v);
    lemma_votes_view_full(v);
    lemma_repl_set(v, my, s.match_index, idx);
    lemma_repl_set_full(v, my, s.match_index, idx);
    assert forall|y: int| #![auto]
        replicator_set(s, c, idx).contains(y) == repl_set(v, my, s.match_index, idx).contains(y)
    by {
        if replicator_set(s, c, idx).contains(y) {
            assert(c.servers.contains(y));
            assert(votes_view(v).contains(y));
            let x = choose|x: u64| y == x as int && v.contains(x);
            // The filter closure at the u64 image is exactly repl_match.
            assert(repl_match(my, s.match_index, idx, x));
            assert(repl_set(v, my, s.match_index, idx).contains(x as int));
        }
        if repl_set(v, my, s.match_index, idx).contains(y) {
            let x = choose|x: u64| #![auto] y == x as int && v.contains(x)
                && repl_match(my, s.match_index, idx, x);
            assert(votes_view(v).contains(x as int));
            assert(c.servers.contains(y));
        }
    }
    assert(replicator_set(s, c, idx) =~= repl_set(v, my, s.match_index, idx));
}

/// Experimental node: the marked fields of the vote + replication +
/// vote-counting paths, plus the ghost log. Still unmarked: timers,
/// match_index / next_index (leader bookkeeping is future work).
pub struct ExpNode {
    pub current_term: u64,
    pub role: ExpRole,
    pub has_voted: bool,
    pub voted_for: u64,
    pub my_id: u64,
    pub raft_log: Vec<ExpLogEntry>,
    pub commit_index: u64,
    pub votes: Vec<u64>,
    pub quorum: u64,
    pub peers: Vec<u64>,
    pub match_index: HashMap<u64, u64>,
    pub next_index: HashMap<u64, u64>,
    pub log: Ghost<Seq<Entry>>,
}

impl ExpNode {
    /// Coupling: the marked fields of the concrete state agree with the
    /// replayed abstract state -- alpha(self) == replay(log) restricted
    /// to the marked slice.
    pub open spec fn coupled(self) -> bool {
        let r = replay(self.log@);
        &&& r.current_term == self.current_term as int
        &&& r.role == self.role.view()
        &&& r.has_voted == self.has_voted
        &&& r.voted_for == self.voted_for as int
        &&& r.log == log_view(self.raft_log@)
        &&& r.commit_index == self.commit_index as int
        &&& r.votes_granted == votes_view(self.votes@)
        &&& r.match_index == self.match_index@
        &&& r.next_index == self.next_index@
    }

    /// The constants the node was configured with agree with the ghost
    /// constants: id, quorum threshold, and cluster membership.
    pub open spec fn c_bound(self, c: LConstants) -> bool {
        &&& c.my_id == self.my_id as int
        &&& c.quorum_size == self.quorum as int
        &&& forall|x: u64| self.peers@.contains(x) == c.servers.contains(x as int)
    }

    /// The handler-boundary invariant: coupling + refinement of the
    /// closed prefix + fully closed (contract-① exit discipline) +
    /// well-formed + duplicate-free vote tracking (so cardinality
    /// equals count). Deliberately broken mid-action; re-established
    /// at every Close and every handler exit.
    pub open spec fn inv(self, c: LConstants) -> bool {
        &&& self.coupled()
        &&& log_inv(self.log@, c)
        &&& fully_closed(self.log@)
        &&& wf(self.log@)
        &&& self.votes@.no_duplicates()
    }

    /// The verified base case of the induction: a fresh node satisfies
    /// inv for every choice of constants (the bindings in c_bound are a
    /// separate per-call hypothesis).
    pub fn new(my_id: u64, quorum: u64, peers: Vec<u64>) -> (node: Self)
        ensures
            forall|c: LConstants| #[trigger] node.inv(c),
            node.my_id == my_id,
            node.quorum == quorum,
            node.peers == peers,
    {
        let node = ExpNode {
            current_term: 0,
            role: ExpRole::Follower,
            has_voted: false,
            voted_for: 0,
            my_id,
            raft_log: Vec::new(),
            commit_index: 0,
            votes: Vec::new(),
            quorum,
            peers,
            match_index: HashMap::new(),
            next_index: HashMap::new(),
            log: Ghost(Seq::<Entry>::empty()),
        };
        proof {
            assert(replay(node.log@) == init_state());
            assert(node.raft_log@ =~= Seq::<ExpLogEntry>::empty());
            assert(log_view(node.raft_log@) =~= Seq::<LLogEntry>::empty());
            assert(node.votes@ =~= Seq::<u64>::empty());
            assert(votes_view(node.votes@) =~= Set::<int>::empty());
            assert(node.coupled());
            assert forall|c: LConstants| #[trigger] node.inv(c) by {
                lemma_empty_log_refines(c);
            }
        }
        node
    }

    fn role_is_leader(&self) -> (b: bool)
        ensures
            b == (self.role is Leader),
    {
        match &self.role {
            ExpRole::Leader => true,
            _ => false,
        }
    }

    fn role_is_candidate(&self) -> (b: bool)
        ensures
            b == (self.role is Candidate),
    {
        match &self.role {
            ExpRole::Candidate => true,
            _ => false,
        }
    }

    // -----------------------------------------------------------
    // Level 0 (innermost): clears vote state. Mutates state and
    // appends Set entries; knows nothing about action boundaries.
    // -----------------------------------------------------------

    fn reset(&mut self, term: u64)
        requires
            old(self).coupled(),
        ensures
            self.coupled(),
            self.current_term == term,
            self.has_voted == false,
            self.voted_for == 0u64,
            self.role == old(self).role,
            self.my_id == old(self).my_id,
            self.raft_log == old(self).raft_log,
            self.commit_index == old(self).commit_index,
            self.votes@ == Seq::<u64>::empty(),
            self.quorum == old(self).quorum,
            self.peers == old(self).peers,
            self.log@ == old(self).log@
                .push(Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)))
                .push(Entry::Set(LogField::HasVoted, LogValue::VBool(false)))
                .push(Entry::Set(LogField::VotedFor, LogValue::VInt(0int)))
                .push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()))),
            replay(self.log@) == (LState {
                current_term: term as int,
                has_voted: false,
                voted_for: 0int,
                votes_granted: Set::<int>::empty(),
                ..replay(old(self).log@)
            }),
    {
        let ghost l0 = self.log@;

        self.current_term = term;
        let ghost e1 = Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int));
        self.log = Ghost(self.log@.push(e1));
        proof { lemma_replay_push_set(l0, LogField::CurrentTerm, LogValue::VInt(term as int)); }
        let ghost l1 = self.log@;

        self.has_voted = false;
        let ghost e2 = Entry::Set(LogField::HasVoted, LogValue::VBool(false));
        self.log = Ghost(self.log@.push(e2));
        proof { lemma_replay_push_set(l1, LogField::HasVoted, LogValue::VBool(false)); }
        let ghost l2 = self.log@;

        self.voted_for = 0;
        let ghost e3 = Entry::Set(LogField::VotedFor, LogValue::VInt(0int));
        self.log = Ghost(self.log@.push(e3));
        proof { lemma_replay_push_set(l2, LogField::VotedFor, LogValue::VInt(0int)); }
        let ghost l3 = self.log@;

        self.votes = Vec::new();
        let ghost e4 = Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));
        self.log = Ghost(self.log@.push(e4));
        proof { lemma_replay_push_set(l3, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())); }
    }

    // -----------------------------------------------------------
    // Level 1 (middle): steps down. Also mutates state; also does
    // not close anything.
    // -----------------------------------------------------------

    fn become_follower(&mut self, term: u64)
        requires
            old(self).coupled(),
        ensures
            self.coupled(),
            self.current_term == term,
            self.role == ExpRole::Follower,
            self.has_voted == false,
            self.voted_for == 0u64,
            self.my_id == old(self).my_id,
            self.raft_log == old(self).raft_log,
            self.commit_index == old(self).commit_index,
            self.votes@ == Seq::<u64>::empty(),
            self.quorum == old(self).quorum,
            self.peers == old(self).peers,
            self.log@ == old(self).log@
                .push(Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)))
                .push(Entry::Set(LogField::HasVoted, LogValue::VBool(false)))
                .push(Entry::Set(LogField::VotedFor, LogValue::VInt(0int)))
                .push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())))
                .push(Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower))),
            replay(self.log@) == (LState {
                current_term: term as int,
                role: LServerRole::Follower,
                has_voted: false,
                voted_for: 0int,
                votes_granted: Set::<int>::empty(),
                ..replay(old(self).log@)
            }),
    {
        self.reset(term);
        let ghost l4 = self.log@;

        self.role = ExpRole::Follower;
        let ghost e5 = Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower));
        self.log = Ghost(self.log@.push(e5));
        proof { lemma_replay_push_set(l4, LogField::Role, LogValue::VRole(LServerRole::Follower)); }
    }

    // -----------------------------------------------------------
    // Level 2 (top): the handlers. Each receives a fully closed
    // log, closes 0..2 actions, and returns a fully closed log.
    // -----------------------------------------------------------

    pub fn handle_request_vote(
        &mut self,
        term: u64,
        candidate_id: u64,
        last_log_index: u64,
        last_log_term: u64,
        Ghost(c): Ghost<LConstants>,
    ) -> (granted: bool)
        requires
            old(self).inv(c),
            old(self).c_bound(c),
        ensures
            self.inv(c),
            self.c_bound(c),
    {
        let ghost l_entry = self.log@;
        let ghost b0 = l_entry.len() as int;
        let ghost s_entry = replay(l_entry);
        proof {
            lemma_fully_closed_props(l_entry);
            assert(l_entry.take(b0) =~= l_entry);
        }

        // -- open the message group --
        let ghost m = LRaftMessage::RequestVote {
            term: term as int,
            candidate: candidate_id as int,
            last_log_index: last_log_index as int,
            last_log_term: last_log_term as int,
        };
        self.log = Ghost(self.log@.push(Entry::Recv(m)));
        proof {
            lemma_push_opener(l_entry, Entry::Recv(m), c);
            lemma_replay_push_passive(l_entry, Entry::Recv(m));
            lemma_sends_between_push_non_send(l_entry, Entry::Recv(m), b0);
        }
        let ghost l_recv = self.log@;

        // -- step down if the candidate's term is newer: closes action #1 --
        if term > self.current_term {
            self.become_follower(term);
            let ghost l_sd = self.log@;
            let ghost sd = ActionLabel::StepDown { new_term: term as int };
            proof {
                let ghost g1 = l_recv.push(Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)));
                let ghost g2 = g1.push(Entry::Set(LogField::HasVoted, LogValue::VBool(false)));
                let ghost g3 = g2.push(Entry::Set(LogField::VotedFor, LogValue::VInt(0int)));
                let ghost g4 = g3.push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())));
                lemma_push_plain(l_recv, Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)), c);
                lemma_push_plain(g1, Entry::Set(LogField::HasVoted, LogValue::VBool(false)), c);
                lemma_push_plain(g2, Entry::Set(LogField::VotedFor, LogValue::VInt(0int)), c);
                lemma_push_plain(g3, Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())), c);
                lemma_push_plain(g4, Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)), c);
                lemma_sends_between_push_non_send(l_recv, Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)), b0);
                lemma_sends_between_push_non_send(g1, Entry::Set(LogField::HasVoted, LogValue::VBool(false)), b0);
                lemma_sends_between_push_non_send(g2, Entry::Set(LogField::VotedFor, LogValue::VInt(0int)), b0);
                lemma_sends_between_push_non_send(g3, Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())), b0);
                lemma_sends_between_push_non_send(g4, Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)), b0);

                assert(replay(l_sd.take(b0)) == s_entry);
                assert(sends_between(l_sd, b0, l_sd.len() as int)
                    == Seq::<LRaftMessage>::empty());
                // Guard from the path condition through the coupling at entry.
                assert(term as int > s_entry.current_term);
                assert(LStepDown(s_entry, replay(l_sd), c, term as int,
                                 sends_between(l_sd, b0, l_sd.len() as int)));
                assert(label_compatible(sd, group_trigger(l_sd, l_sd.len() as int)));
                lemma_push_close(l_sd, sd, c);
            }
            self.log = Ghost(self.log@.push(Entry::Close(sd)));
            proof {
                assert(self.log@.take(last_boundary(self.log@)) =~= self.log@);
            }
        }

        let ghost l_mid = self.log@;
        let ghost b1 = last_boundary(l_mid);
        let ghost s_mid = replay(l_mid);
        proof {
            assert(replay(l_mid.take(b1)) == s_mid);
            assert(group_trigger(l_mid, l_mid.len() as int) == Option::Some(Entry::Recv(m)));
            assert(sends_between(l_mid, b1, l_mid.len() as int)
                == Seq::<LRaftMessage>::empty());
            lemma_last_boundary_is_boundary(l_mid);
        }

        // -- no-op exits: nothing closed; roll the group opener back --
        if term < self.current_term {
            self.log = Ghost(l_entry);
            return false;
        }
        if self.has_voted && self.voted_for != candidate_id {
            self.log = Ghost(l_entry);
            return false;
        }

        // -- grant the vote: closes action #2 (or #1 if no step-down) --
        self.has_voted = true;
        let ghost e_hv = Entry::Set(LogField::HasVoted, LogValue::VBool(true));
        self.log = Ghost(self.log@.push(e_hv));
        proof {
            lemma_push_plain(l_mid, e_hv, c);
            lemma_replay_push_set(l_mid, LogField::HasVoted, LogValue::VBool(true));
            lemma_sends_between_push_non_send(l_mid, e_hv, b1);
        }
        let ghost g5 = self.log@;

        self.voted_for = candidate_id;
        let ghost e_vf = Entry::Set(LogField::VotedFor, LogValue::VInt(candidate_id as int));
        self.log = Ghost(self.log@.push(e_vf));
        proof {
            lemma_push_plain(g5, e_vf, c);
            lemma_replay_push_set(g5, LogField::VotedFor, LogValue::VInt(candidate_id as int));
            lemma_sends_between_push_non_send(g5, e_vf, b1);
        }
        let ghost g6 = self.log@;

        // LGrantVote pins the post-state role to Follower; writing it here
        // is idempotent on the paths that can actually reach a grant.
        self.role = ExpRole::Follower;
        let ghost e_rl = Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower));
        self.log = Ghost(self.log@.push(e_rl));
        proof {
            lemma_push_plain(g6, e_rl, c);
            lemma_replay_push_set(g6, LogField::Role, LogValue::VRole(LServerRole::Follower));
            lemma_sends_between_push_non_send(g6, e_rl, b1);
        }
        let ghost g7 = self.log@;

        // The response the spec demands: its last-log summary comes from
        // the replayed segment-start state.
        let ghost resp = LRaftMessage::VoteResponse {
            term: term as int,
            granted: true,
            voter: c.my_id,
            voter_last_log_index: s_mid.log.len() as int,
            voter_last_log_term: if s_mid.log.len() == 0 { 0int } else {
                s_mid.log[s_mid.log.len() - 1].term
            },
        };
        self.log = Ghost(self.log@.push(Entry::Send(resp)));
        proof {
            lemma_push_plain(g7, Entry::Send(resp), c);
            lemma_replay_push_passive(g7, Entry::Send(resp));
            lemma_sends_between_push_send(g7, resp, b1);
        }
        let ghost l_gv = self.log@;

        let ghost gv = ActionLabel::GrantVote {
            candidate_term: term as int,
            candidate_last_log_term: last_log_term as int,
            candidate_last_log_index: last_log_index as int,
            candidate_id: candidate_id as int,
        };
        proof {
            assert(sends_between(l_gv, b1, l_gv.len() as int) =~= seq![resp]);
            assert(replay(l_gv.take(b1)) == s_mid);
            // Guard: term >= s_mid.current_term from the path condition
            // (either the step-down just set them equal, or the stale-term
            // exit ruled out term < current_term); vote freedom from the
            // has_voted check -- both transported through the coupling.
            assert(term as int >= s_mid.current_term);
            assert(!s_mid.has_voted || s_mid.voted_for == candidate_id as int);
            assert(LGrantVote(s_mid, replay(l_gv), c, term as int,
                              last_log_term as int, last_log_index as int,
                              candidate_id as int,
                              sends_between(l_gv, b1, l_gv.len() as int)));
            assert(label_compatible(gv, group_trigger(l_gv, l_gv.len() as int)));
            lemma_push_close(l_gv, gv, c);
        }
        self.log = Ghost(self.log@.push(Entry::Close(gv)));

        true
    }

    /// Candidate counts a vote; on quorum, becomes leader. The second
    /// dual-action composition: one incoming VoteResponse closes 0, 1
    /// (StepDown alone, or ReceiveVoteGranted alone) or 2
    /// (ReceiveVoteGranted ; BecomeLeader) atomic actions, mirroring the
    /// oracle's lemma_handle_vote_response_refines. The quorum guard is
    /// the first cardinality discharge: a concrete duplicate-free vote
    /// vector's length, transported through votes_view to the spec set's
    /// cardinality.
    #[verifier::rlimit(300)]
    pub fn handle_vote_response(
        &mut self,
        term: u64,
        granted: bool,
        voter: u64,
        voter_last_log_index: u64,
        voter_last_log_term: u64,
        Ghost(c): Ghost<LConstants>,
    )
        requires
            old(self).inv(c),
            old(self).c_bound(c),
        ensures
            self.inv(c),
            self.c_bound(c),
    {
        let ghost l_entry = self.log@;
        let ghost b0 = l_entry.len() as int;
        let ghost s_entry = replay(l_entry);
        proof {
            lemma_fully_closed_props(l_entry);
            assert(l_entry.take(b0) =~= l_entry);
        }

        // -- open the message group --
        let ghost m = LRaftMessage::VoteResponse {
            term: term as int,
            granted: granted,
            voter: voter as int,
            voter_last_log_index: voter_last_log_index as int,
            voter_last_log_term: voter_last_log_term as int,
        };
        self.log = Ghost(self.log@.push(Entry::Recv(m)));
        proof {
            lemma_push_opener(l_entry, Entry::Recv(m), c);
            lemma_replay_push_passive(l_entry, Entry::Recv(m));
            lemma_sends_between_push_non_send(l_entry, Entry::Recv(m), b0);
        }
        let ghost l_recv = self.log@;

        // -- higher term: step down; a follower counts no votes, so this
        //    is the only action this call closes --
        if term > self.current_term {
            self.become_follower(term);
            let ghost l_sd = self.log@;
            let ghost sd = ActionLabel::StepDown { new_term: term as int };
            proof {
                let ghost g1 = l_recv.push(Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)));
                let ghost g2 = g1.push(Entry::Set(LogField::HasVoted, LogValue::VBool(false)));
                let ghost g3 = g2.push(Entry::Set(LogField::VotedFor, LogValue::VInt(0int)));
                let ghost g4 = g3.push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())));
                lemma_push_plain(l_recv, Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)), c);
                lemma_push_plain(g1, Entry::Set(LogField::HasVoted, LogValue::VBool(false)), c);
                lemma_push_plain(g2, Entry::Set(LogField::VotedFor, LogValue::VInt(0int)), c);
                lemma_push_plain(g3, Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())), c);
                lemma_push_plain(g4, Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)), c);
                lemma_sends_between_push_non_send(l_recv, Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)), b0);
                lemma_sends_between_push_non_send(g1, Entry::Set(LogField::HasVoted, LogValue::VBool(false)), b0);
                lemma_sends_between_push_non_send(g2, Entry::Set(LogField::VotedFor, LogValue::VInt(0int)), b0);
                lemma_sends_between_push_non_send(g3, Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())), b0);
                lemma_sends_between_push_non_send(g4, Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)), b0);

                assert(replay(l_sd.take(b0)) == s_entry);
                assert(sends_between(l_sd, b0, l_sd.len() as int)
                    == Seq::<LRaftMessage>::empty());
                assert(term as int > s_entry.current_term);
                assert(LStepDown(s_entry, replay(l_sd), c, term as int,
                                 sends_between(l_sd, b0, l_sd.len() as int)));
                assert(label_compatible(sd, group_trigger(l_sd, l_sd.len() as int)));
                lemma_push_close(l_sd, sd, c);
            }
            self.log = Ghost(self.log@.push(Entry::Close(sd)));
            return;
        }

        // -- no-op exits: nothing closed; roll the group opener back --
        if !self.role_is_candidate() {
            self.log = Ghost(l_entry);
            return;
        }
        if term < self.current_term {
            self.log = Ghost(l_entry);
            return;
        }
        if !granted {
            self.log = Ghost(l_entry);
            return;
        }
        if !vec_contains(&self.peers, voter) {
            self.log = Ghost(l_entry);
            return;
        }

        // -- count the vote: closes ReceiveVoteGranted --
        let ghost prev_votes = self.votes@;
        let already = vec_contains(&self.votes, voter);
        if !already {
            self.votes.push(voter);
            proof {
                assert(self.votes@ == prev_votes.push(voter));
                assert forall|i: int, j: int|
                    0 <= i < self.votes@.len() && 0 <= j < self.votes@.len() && i != j
                    implies self.votes@[i] != self.votes@[j]
                by {
                    let n = prev_votes.len() as int;
                    if i < n && j < n {
                    } else if i < n && j == n {
                        if prev_votes[i] == voter {
                            assert(prev_votes.contains(voter));
                        }
                    } else if j < n && i == n {
                        if prev_votes[j] == voter {
                            assert(prev_votes.contains(voter));
                        }
                    }
                }
                assert(self.votes@.no_duplicates());
            }
        }
        let ghost new_votes = votes_view(self.votes@);
        proof {
            // In both cases the new abstract set is exactly insert(voter).
            lemma_votes_view(prev_votes);
            if already {
                assert(votes_view(prev_votes).insert(voter as int) =~= votes_view(prev_votes));
            } else {
                assert(self.votes@.drop_last() =~= prev_votes);
                assert(new_votes == votes_view(prev_votes).insert(voter as int));
            }
            assert(new_votes == s_entry.votes_granted.insert(voter as int));
        }
        let ghost e_v = Entry::Set(LogField::VotesGranted, LogValue::VIntSet(new_votes));
        self.log = Ghost(self.log@.push(e_v));
        proof {
            lemma_push_plain(l_recv, e_v, c);
            lemma_replay_push_set(l_recv, LogField::VotesGranted, LogValue::VIntSet(new_votes));
            lemma_sends_between_push_non_send(l_recv, e_v, b0);
        }
        let ghost l_rv = self.log@;

        let ghost rvg = ActionLabel::ReceiveVoteGranted {
            vote_term: term as int,
            vote_granted: granted,
            voter: voter as int,
        };
        proof {
            assert(sends_between(l_rv, b0, l_rv.len() as int)
                == Seq::<LRaftMessage>::empty());
            assert(replay(l_rv.take(b0)) == s_entry);
            // Guards: Candidate from the role check, granted from the path,
            // membership from the peers binding -- through the coupling.
            assert(c.servers.contains(voter as int));
            assert(LReceiveVoteGranted(s_entry, replay(l_rv), c, term as int, granted,
                                       voter as int,
                                       sends_between(l_rv, b0, l_rv.len() as int)));
            assert(label_compatible(rvg, group_trigger(l_rv, l_rv.len() as int)));
            lemma_push_close(l_rv, rvg, c);
        }
        self.log = Ghost(self.log@.push(Entry::Close(rvg)));
        proof {
            assert(self.log@.take(last_boundary(self.log@)) =~= self.log@);
        }
        let ghost l_v = self.log@;
        let ghost b1 = l_v.len() as int;
        let ghost s_v = replay(l_v);

        // -- quorum reached: closes BecomeLeader --
        if self.votes.len() as u64 >= self.quorum {
            self.role = ExpRole::Leader;
            let ghost e_r = Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Leader));
            self.log = Ghost(self.log@.push(e_r));
            proof {
                lemma_push_plain(l_v, e_r, c);
                lemma_replay_push_set(l_v, LogField::Role, LogValue::VRole(LServerRole::Leader));
                lemma_sends_between_push_non_send(l_v, e_r, b1);
            }
            let ghost q1 = self.log@;

            self.match_index = HashMap::new();
            let ghost e_m = Entry::Set(LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty()));
            self.log = Ghost(self.log@.push(e_m));
            proof {
                lemma_push_plain(q1, e_m, c);
                lemma_replay_push_set(q1, LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty()));
                lemma_sends_between_push_non_send(q1, e_m, b1);
            }
            let ghost q2 = self.log@;

            self.next_index = HashMap::new();
            let ghost e_n = Entry::Set(LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty()));
            self.log = Ghost(self.log@.push(e_n));
            proof {
                lemma_push_plain(q2, e_n, c);
                lemma_replay_push_set(q2, LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty()));
                lemma_sends_between_push_non_send(q2, e_n, b1);
            }
            let ghost l_bl = self.log@;

            let ghost bl = ActionLabel::BecomeLeader;
            proof {
                assert(l_v.take(b1) =~= l_v);
                assert(replay(l_bl.take(b1)) == s_v);
                assert(sends_between(l_bl, b1, l_bl.len() as int)
                    == Seq::<LRaftMessage>::empty());
                // The cardinality discharge: concrete count -> abstract set size.
                lemma_votes_view_len(self.votes@);
                assert(s_v.votes_granted == votes_view(self.votes@));
                assert(s_v.votes_granted.len() >= c.quorum_size);
                assert(s_v.role is Candidate);
                assert(LBecomeLeader(s_v, replay(l_bl), c,
                                     sends_between(l_bl, b1, l_bl.len() as int)));
                assert(label_compatible(bl, group_trigger(l_bl, l_bl.len() as int)));
                lemma_push_close(l_bl, bl, c);
            }
            self.log = Ghost(self.log@.push(Entry::Close(bl)));
        }
    }

    /// Leader processes an AppendEntries response: success updates the
    /// follower's progress (match/next index -- the Map coupling), reject
    /// backtracks next_index. Higher term steps down instead.
    #[verifier::rlimit(300)]
    pub fn handle_append_response(
        &mut self,
        term: u64,
        success: bool,
        match_index_arg: u64,
        follower: u64,
        Ghost(c): Ghost<LConstants>,
    )
        requires
            old(self).inv(c),
            old(self).c_bound(c),
        ensures
            self.inv(c),
            self.c_bound(c),
    {
        let ghost l_entry = self.log@;
        let ghost b0 = l_entry.len() as int;
        let ghost s_entry = replay(l_entry);
        proof {
            lemma_fully_closed_props(l_entry);
            assert(l_entry.take(b0) =~= l_entry);
        }

        let ghost m = LRaftMessage::AppendResponse {
            term: term as int,
            success: success,
            match_index: match_index_arg as int,
            follower: follower as int,
        };
        self.log = Ghost(self.log@.push(Entry::Recv(m)));
        proof {
            lemma_push_opener(l_entry, Entry::Recv(m), c);
            lemma_replay_push_passive(l_entry, Entry::Recv(m));
            lemma_sends_between_push_non_send(l_entry, Entry::Recv(m), b0);
        }
        let ghost l_recv = self.log@;

        // -- higher term: step down; the only action of this call --
        if term > self.current_term {
            self.become_follower(term);
            let ghost l_sd = self.log@;
            let ghost sd = ActionLabel::StepDown { new_term: term as int };
            proof {
                let ghost g1 = l_recv.push(Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)));
                let ghost g2 = g1.push(Entry::Set(LogField::HasVoted, LogValue::VBool(false)));
                let ghost g3 = g2.push(Entry::Set(LogField::VotedFor, LogValue::VInt(0int)));
                let ghost g4 = g3.push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())));
                lemma_push_plain(l_recv, Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)), c);
                lemma_push_plain(g1, Entry::Set(LogField::HasVoted, LogValue::VBool(false)), c);
                lemma_push_plain(g2, Entry::Set(LogField::VotedFor, LogValue::VInt(0int)), c);
                lemma_push_plain(g3, Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())), c);
                lemma_push_plain(g4, Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)), c);
                lemma_sends_between_push_non_send(l_recv, Entry::Set(LogField::CurrentTerm, LogValue::VInt(term as int)), b0);
                lemma_sends_between_push_non_send(g1, Entry::Set(LogField::HasVoted, LogValue::VBool(false)), b0);
                lemma_sends_between_push_non_send(g2, Entry::Set(LogField::VotedFor, LogValue::VInt(0int)), b0);
                lemma_sends_between_push_non_send(g3, Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())), b0);
                lemma_sends_between_push_non_send(g4, Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)), b0);
                assert(replay(l_sd.take(b0)) == s_entry);
                assert(sends_between(l_sd, b0, l_sd.len() as int)
                    == Seq::<LRaftMessage>::empty());
                assert(term as int > s_entry.current_term);
                assert(LStepDown(s_entry, replay(l_sd), c, term as int,
                                 sends_between(l_sd, b0, l_sd.len() as int)));
                assert(label_compatible(sd, group_trigger(l_sd, l_sd.len() as int)));
                lemma_push_close(l_sd, sd, c);
            }
            self.log = Ghost(self.log@.push(Entry::Close(sd)));
            return;
        }

        // -- no-op exits --
        if !self.role_is_leader() {
            self.log = Ghost(l_entry);
            return;
        }
        if !vec_contains(&self.peers, follower) {
            self.log = Ghost(l_entry);
            return;
        }

        if success {
            // Bounds guards demanded by the spec (and by u64_inc).
            if match_index_arg > self.raft_log.len() as u64 {
                self.log = Ghost(l_entry);
                return;
            }
            if match_index_arg == u64::MAX {
                self.log = Ghost(l_entry);
                return;
            }

            self.match_index.insert(follower, match_index_arg);
            let ghost e_m = Entry::Set(LogField::MatchIndex, LogValue::VU64Map(self.match_index@));
            self.log = Ghost(self.log@.push(e_m));
            proof {
                lemma_push_plain(l_recv, e_m, c);
                lemma_replay_push_set(l_recv, LogField::MatchIndex, LogValue::VU64Map(self.match_index@));
                lemma_sends_between_push_non_send(l_recv, e_m, b0);
            }
            let ghost g1 = self.log@;

            self.next_index.insert(follower, match_index_arg + 1);
            let ghost e_n = Entry::Set(LogField::NextIndex, LogValue::VU64Map(self.next_index@));
            self.log = Ghost(self.log@.push(e_n));
            proof {
                lemma_push_plain(g1, e_n, c);
                lemma_replay_push_set(g1, LogField::NextIndex, LogValue::VU64Map(self.next_index@));
                lemma_sends_between_push_non_send(g1, e_n, b0);
            }
            let ghost l_h = self.log@;

            let ghost lab = ActionLabel::HandleAppendResponse {
                resp_term: term as int,
                resp_success: success,
                resp_match_index: match_index_arg as int,
                resp_follower: follower as int,
                follower: follower,
                new_match_index: match_index_arg,
            };
            proof {
                assert(sends_between(l_h, b0, l_h.len() as int)
                    == Seq::<LRaftMessage>::empty());
                assert(replay(l_h.take(b0)) == s_entry);
                assert(c.servers.contains(follower as int));
                assert(s_entry.log.len() == self.raft_log@.len());
                assert(u64_inc(match_index_arg) == match_index_arg + 1);
                assert(LHandleAppendResponse(
                    s_entry, replay(l_h), c,
                    term as int, success, match_index_arg as int, follower as int,
                    follower, match_index_arg,
                    sends_between(l_h, b0, l_h.len() as int)));
                assert(label_compatible(lab, group_trigger(l_h, l_h.len() as int)));
                lemma_push_close(l_h, lab, c);
            }
            self.log = Ghost(self.log@.push(Entry::Close(lab)));
        } else {
            // -- reject: backtrack next_index if we track this follower --
            let ghost l_before = self.log@;
            if self.next_index.contains_key(&follower) {
                let ni: u64 = *self.next_index.get(&follower).unwrap();
                if ni > 0 {
                    self.next_index.insert(follower, ni - 1);
                    let ghost e_n = Entry::Set(LogField::NextIndex, LogValue::VU64Map(self.next_index@));
                    self.log = Ghost(self.log@.push(e_n));
                    proof {
                        lemma_push_plain(l_before, e_n, c);
                        lemma_replay_push_set(l_before, LogField::NextIndex, LogValue::VU64Map(self.next_index@));
                        lemma_sends_between_push_non_send(l_before, e_n, b0);
                        assert(u64_dec(s_entry.next_index[follower]) == ni - 1);
                    }
                }
            }
            let ghost l_h = self.log@;

            let ghost lab = ActionLabel::HandleAppendReject {
                resp_term: term as int,
                resp_success: success,
                resp_match_index: match_index_arg as int,
                resp_follower: follower as int,
                follower: follower,
            };
            proof {
                assert(sends_between(l_h, b0, l_h.len() as int)
                    == Seq::<LRaftMessage>::empty());
                assert(replay(l_h.take(b0)) == s_entry);
                assert(c.servers.contains(follower as int));
                assert(LHandleAppendReject(
                    s_entry, replay(l_h), c,
                    term as int, success, match_index_arg as int, follower as int,
                    follower,
                    sends_between(l_h, b0, l_h.len() as int)));
                assert(label_compatible(lab, group_trigger(l_h, l_h.len() as int)));
                lemma_push_close(l_h, lab, c);
            }
            self.log = Ghost(self.log@.push(Entry::Close(lab)));
        }
    }

    /// Leader pushes the next entry (or a heartbeat) to a follower: a
    /// spontaneous action whose guards are all data-dependent -- computed
    /// from the concrete log and discharged through log_view indexing.
    /// Pure output: the segment writes nothing.
    pub fn on_send_append_entries(&mut self, follower: u64, Ghost(c): Ghost<LConstants>)
        requires
            old(self).inv(c),
            old(self).c_bound(c),
        ensures
            self.inv(c),
            self.c_bound(c),
    {
        if !self.role_is_leader() {
            return;
        }
        if !vec_contains(&self.peers, follower) {
            return;
        }

        let ni: u64 = if self.next_index.contains_key(&follower) {
            *self.next_index.get(&follower).unwrap()
        } else {
            1
        };
        if ni == 0 {
            return;
        }
        let prev: u64 = ni - 1;
        let len_u: u64 = self.raft_log.len() as u64;
        if prev > len_u {
            return;
        }

        // Send the entry at `prev` if there is one of our own term,
        // otherwise a heartbeat (the spec only models replicating
        // current-term entries).
        let mut has_entry: bool = false;
        let mut entry_value: u64 = 0;
        if prev < len_u {
            let e_term = self.raft_log[prev as usize].term;
            if e_term == self.current_term {
                has_entry = true;
                entry_value = self.raft_log[prev as usize].value;
            } else {
                return;
            }
        }
        let prev_term: u64 = if prev > 0 {
            self.raft_log[(prev - 1) as usize].term
        } else {
            0
        };

        let ghost l_entry = self.log@;
        let ghost b0 = l_entry.len() as int;
        let ghost s0 = replay(l_entry);
        proof {
            lemma_fully_closed_props(l_entry);
            assert(l_entry.take(b0) =~= l_entry);
            assert(s0.log.len() == self.raft_log@.len());
        }

        self.log = Ghost(self.log@.push(Entry::Tick));
        proof {
            lemma_push_opener(l_entry, Entry::Tick, c);
            lemma_replay_push_passive(l_entry, Entry::Tick);
            lemma_sends_between_push_non_send(l_entry, Entry::Tick, b0);
        }
        let ghost t0 = self.log@;

        let ghost msg = LRaftMessage::AppendEntries {
            term: s0.current_term,
            leader: c.my_id,
            prev_index: prev as int,
            prev_term: prev_term as int,
            value: entry_value as int,
            has_entry: has_entry,
            leader_commit: s0.commit_index,
        };
        self.log = Ghost(self.log@.push(Entry::Send(msg)));
        proof {
            lemma_push_plain(t0, Entry::Send(msg), c);
            lemma_replay_push_passive(t0, Entry::Send(msg));
            lemma_sends_between_push_send(t0, msg, b0);
        }
        let ghost l_fin = self.log@;

        let ghost lab = ActionLabel::SendAppendEntries {
            follower: follower as int,
            entry_value: entry_value as int,
            prev_log_index: prev as int,
            prev_log_term: prev_term as int,
            has_entry: has_entry,
        };
        proof {
            assert(sends_between(l_fin, b0, l_fin.len() as int) =~= seq![msg]);
            assert(replay(l_fin.take(b0)) == s0);
            assert(replay(l_fin) == s0);
            assert(c.servers.contains(follower as int));
            // Data-dependent guards, through log_view indexing.
            if prev > 0 {
                assert(s0.log[prev as int - 1].term == prev_term as int);
            }
            if has_entry {
                assert(s0.log[prev as int].value == entry_value as int);
                assert(s0.log[prev as int].term == s0.current_term);
            }
            assert(LSendAppendEntries(
                s0, replay(l_fin), c,
                follower as int, entry_value as int, prev as int, prev_term as int,
                has_entry,
                sends_between(l_fin, b0, l_fin.len() as int)));
            assert(label_compatible(lab, group_trigger(l_fin, l_fin.len() as int)));
            lemma_push_close(l_fin, lab, c);
        }
        self.log = Ghost(self.log@.push(Entry::Close(lab)));
    }

    /// Leader advances the commit index: a spontaneous action whose guard
    /// is the quorum-replication count -- the hardest guard in the
    /// protocol, and one that today's tla-rs never discharges (the
    /// generated CAdvanceCommitIndex takes it as a requires pushed to the
    /// unverified host). Here the concrete counting loop is proved against
    /// the spec's set-cardinality filter.
    pub fn on_advance_commit(&mut self, nci: u64, Ghost(c): Ghost<LConstants>)
        requires
            old(self).inv(c),
            old(self).c_bound(c),
            // The quorum-cardinality argument additionally needs the exact
            // membership set and duplicate-free peer bookkeeping.
            c.servers == votes_view(old(self).peers@),
            old(self).peers@.no_duplicates(),
        ensures
            self.inv(c),
            self.c_bound(c),
            c.servers == votes_view(self.peers@),
            self.peers@.no_duplicates(),
    {
        if !self.role_is_leader() {
            return;
        }
        if nci <= self.commit_index {
            return;
        }
        if nci > self.raft_log.len() as u64 {
            return;
        }
        if self.raft_log[(nci - 1) as usize].term != self.current_term {
            return;
        }

        // -- count replicated peers (self counts; followers via match_index) --
        let mut count: u64 = 0;
        let mut i: usize = 0;
        while i < self.peers.len()
            invariant
                i <= self.peers@.len(),
                count as int == repl_seq_count(
                    self.peers@.take(i as int), self.my_id, self.match_index@, nci as int),
                count as int <= i as int,
            decreases self.peers@.len() - i,
        {
            let p = self.peers[i];
            let mut matched = p == self.my_id;
            if !matched {
                if self.match_index.contains_key(&p) {
                    if *self.match_index.get(&p).unwrap() >= nci {
                        matched = true;
                    }
                }
            }
            proof {
                let tk = self.peers@.take(i as int + 1);
                assert(tk.drop_last() =~= self.peers@.take(i as int));
                assert(tk.last() == p);
                assert(matched == repl_match(self.my_id, self.match_index@, nci as int, p));
            }
            if matched {
                count = count + 1;
            }
            i = i + 1;
        }
        proof {
            assert(self.peers@.take(self.peers@.len() as int) =~= self.peers@);
        }
        if count < self.quorum {
            return;
        }

        // -- guards all hold: fire the action --
        let ghost l_entry = self.log@;
        let ghost b0 = l_entry.len() as int;
        let ghost s0 = replay(l_entry);
        proof {
            lemma_fully_closed_props(l_entry);
            assert(l_entry.take(b0) =~= l_entry);
            assert(s0.log.len() == self.raft_log@.len());
        }

        self.log = Ghost(self.log@.push(Entry::Tick));
        proof {
            lemma_push_opener(l_entry, Entry::Tick, c);
            lemma_replay_push_passive(l_entry, Entry::Tick);
            lemma_sends_between_push_non_send(l_entry, Entry::Tick, b0);
        }
        let ghost t0 = self.log@;

        self.commit_index = nci;
        let ghost e_ci = Entry::Set(LogField::CommitIndex, LogValue::VInt(nci as int));
        self.log = Ghost(self.log@.push(e_ci));
        proof {
            lemma_push_plain(t0, e_ci, c);
            lemma_replay_push_set(t0, LogField::CommitIndex, LogValue::VInt(nci as int));
            lemma_sends_between_push_non_send(t0, e_ci, b0);
        }
        let ghost t1 = self.log@;

        let ghost lab = ActionLabel::AdvanceCommitIndex { new_commit_index: nci as int };
        proof {
            assert(sends_between(t1, b0, t1.len() as int) == Seq::<LRaftMessage>::empty());
            assert(replay(t1.take(b0)) == s0);
            // The quorum guard: loop count -> closure-free set cardinality
            // -> the spec's filter cardinality.
            lemma_replicator_count_is_set(s0, c, nci as int);
            lemma_replicator_set_concrete(s0, c, nci as int, self.peers@, self.my_id);
            lemma_repl_set_count(self.peers@, self.my_id, s0.match_index, nci as int);
            assert(replicator_count(s0, c, nci as int) >= c.quorum_size);
            // The remaining guards, from path conditions through coupling.
            assert(s0.log[nci as int - 1].term == s0.current_term);
            assert(LAdvanceCommitIndex(s0, replay(t1), c, nci as int,
                                       sends_between(t1, b0, t1.len() as int)));
            assert(label_compatible(lab, group_trigger(t1, t1.len() as int)));
            lemma_push_close(t1, lab, c);
        }
        self.log = Ghost(self.log@.push(Entry::Close(lab)));
    }

    /// Timer-driven election: a spontaneous (Tick-triggered) action.
    pub fn on_timeout(&mut self, Ghost(c): Ghost<LConstants>)
        requires
            old(self).inv(c),
            old(self).c_bound(c),
        ensures
            self.inv(c),
            self.c_bound(c),
    {
        if self.role_is_leader() {
            return;
        }
        if self.current_term == u64::MAX {
            // Impl-side overflow guard: dropping the timeout is a subset
            // of the spec's behaviors.
            return;
        }

        let ghost l_entry = self.log@;
        let ghost b0 = l_entry.len() as int;
        let ghost s0 = replay(l_entry);
        proof {
            lemma_fully_closed_props(l_entry);
            assert(l_entry.take(b0) =~= l_entry);
            // Guard fact, captured before any mutation.
            assert(s0.role is Follower || s0.role is Candidate);
        }

        // -- open the spontaneous group --
        self.log = Ghost(self.log@.push(Entry::Tick));
        proof {
            lemma_push_opener(l_entry, Entry::Tick, c);
            lemma_replay_push_passive(l_entry, Entry::Tick);
            lemma_sends_between_push_non_send(l_entry, Entry::Tick, b0);
        }
        let ghost t0 = self.log@;

        let new_term = self.current_term + 1;
        self.current_term = new_term;
        let ghost e1 = Entry::Set(LogField::CurrentTerm, LogValue::VInt(new_term as int));
        self.log = Ghost(self.log@.push(e1));
        proof {
            lemma_push_plain(t0, e1, c);
            lemma_replay_push_set(t0, LogField::CurrentTerm, LogValue::VInt(new_term as int));
            lemma_sends_between_push_non_send(t0, e1, b0);
        }
        let ghost t1 = self.log@;

        self.role = ExpRole::Candidate;
        let ghost e2 = Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Candidate));
        self.log = Ghost(self.log@.push(e2));
        proof {
            lemma_push_plain(t1, e2, c);
            lemma_replay_push_set(t1, LogField::Role, LogValue::VRole(LServerRole::Candidate));
            lemma_sends_between_push_non_send(t1, e2, b0);
        }
        let ghost t2 = self.log@;

        self.has_voted = true;
        let ghost e3 = Entry::Set(LogField::HasVoted, LogValue::VBool(true));
        self.log = Ghost(self.log@.push(e3));
        proof {
            lemma_push_plain(t2, e3, c);
            lemma_replay_push_set(t2, LogField::HasVoted, LogValue::VBool(true));
            lemma_sends_between_push_non_send(t2, e3, b0);
        }
        let ghost t3 = self.log@;

        self.voted_for = self.my_id;
        let ghost e4 = Entry::Set(LogField::VotedFor, LogValue::VInt(c.my_id));
        self.log = Ghost(self.log@.push(e4));
        proof {
            lemma_push_plain(t3, e4, c);
            lemma_replay_push_set(t3, LogField::VotedFor, LogValue::VInt(c.my_id));
            lemma_sends_between_push_non_send(t3, e4, b0);
        }
        let ghost t4 = self.log@;

        // Vote for self: the concrete vote set becomes {my_id}.
        self.votes = Vec::new();
        self.votes.push(self.my_id);
        let ghost e5 = Entry::Set(LogField::VotesGranted,
                                  LogValue::VIntSet(Set::<int>::empty().insert(c.my_id)));
        self.log = Ghost(self.log@.push(e5));
        proof {
            lemma_push_plain(t4, e5, c);
            lemma_replay_push_set(t4, LogField::VotesGranted,
                                  LogValue::VIntSet(Set::<int>::empty().insert(c.my_id)));
            lemma_sends_between_push_non_send(t4, e5, b0);
            let ghost vs = self.votes@;
            assert(vs.drop_last() =~= Seq::<u64>::empty());
            assert(votes_view(vs.drop_last()) == Set::<int>::empty());
            assert(votes_view(vs) == votes_view(vs.drop_last()).insert(vs.last() as int));
            assert(votes_view(self.votes@) == Set::<int>::empty().insert(c.my_id));
            assert(self.votes@.no_duplicates());
        }
        let ghost t5 = self.log@;

        // The RequestVote broadcast payload the spec demands.
        let ghost rv = LRaftMessage::RequestVote {
            term: s0.current_term + 1,
            candidate: c.my_id,
            last_log_index: s0.log.len() as int,
            last_log_term: if s0.log.len() == 0 { 0int } else {
                s0.log[s0.log.len() - 1].term
            },
        };
        self.log = Ghost(self.log@.push(Entry::Send(rv)));
        proof {
            lemma_push_plain(t5, Entry::Send(rv), c);
            lemma_replay_push_passive(t5, Entry::Send(rv));
            lemma_sends_between_push_send(t5, rv, b0);
        }
        let ghost t6 = self.log@;

        let ghost lab = ActionLabel::Timeout;
        proof {
            assert(sends_between(t6, b0, t6.len() as int) =~= seq![rv]);
            assert(replay(t6.take(b0)) == s0);
            assert(LTimeout(s0, replay(t6), c, sends_between(t6, b0, t6.len() as int)));
            assert(label_compatible(lab, group_trigger(t6, t6.len() as int)));
            lemma_push_close(t6, lab, c);
        }
        self.log = Ghost(self.log@.push(Entry::Close(lab)));
    }

    // -----------------------------------------------------------
    // The event loop: LNext inside the verified region. Which
    // action fires, and when, is decided under inv().
    // -----------------------------------------------------------

    pub fn next(
        &mut self,
        packet: Option<ExpMsg>,
        timeout_fired: bool,
        Ghost(c): Ghost<LConstants>,
    )
        requires
            old(self).inv(c),
            old(self).c_bound(c),
        ensures
            self.inv(c),
            self.c_bound(c),
    {
        match packet {
            Option::Some(msg) => {
                match msg {
                    ExpMsg::RequestVote { term, candidate_id, last_log_index, last_log_term } => {
                        let _ = self.handle_request_vote(
                            term, candidate_id, last_log_index, last_log_term, Ghost(c));
                    },
                    ExpMsg::VoteResponse {
                        term, granted, voter, voter_last_log_index, voter_last_log_term,
                    } => {
                        self.handle_vote_response(
                            term, granted, voter, voter_last_log_index, voter_last_log_term,
                            Ghost(c));
                    },
                    ExpMsg::AppendEntries {
                        term, leader, prev_index, prev_term, value, has_entry, leader_commit,
                    } => {
                        let _ = self.handle_append_entries(
                            term, leader, prev_index, prev_term, value, has_entry,
                            leader_commit, Ghost(c));
                    },
                    ExpMsg::AppendResponse { term, success, match_index, follower } => {
                        self.handle_append_response(term, success, match_index, follower, Ghost(c));
                    },
                }
            },
            Option::None => {
                if timeout_fired {
                    self.on_timeout(Ghost(c));
                }
            },
        }
    }

    /// Client request: a spontaneous action, leader-only. First use of a
    /// marked non-scalar field (the raft log itself).
    pub fn on_client_request(&mut self, value: u64, Ghost(c): Ghost<LConstants>)
        requires
            old(self).inv(c),
            old(self).c_bound(c),
        ensures
            self.inv(c),
            self.c_bound(c),
    {
        if !self.role_is_leader() {
            return;
        }

        let ghost l_entry = self.log@;
        let ghost b0 = l_entry.len() as int;
        let ghost s0 = replay(l_entry);
        proof {
            lemma_fully_closed_props(l_entry);
            assert(l_entry.take(b0) =~= l_entry);
            assert(s0.role is Leader);
        }

        self.log = Ghost(self.log@.push(Entry::Tick));
        proof {
            lemma_push_opener(l_entry, Entry::Tick, c);
            lemma_replay_push_passive(l_entry, Entry::Tick);
            lemma_sends_between_push_non_send(l_entry, Entry::Tick, b0);
        }
        let ghost t0 = self.log@;

        let new_entry = ExpLogEntry { term: self.current_term, value };
        self.raft_log.push(new_entry);
        let ghost new_log_v = log_view(self.raft_log@);
        let ghost e1 = Entry::Set(LogField::RaftLog, LogValue::VLog(new_log_v));
        self.log = Ghost(self.log@.push(e1));
        proof {
            assert(new_log_v =~= s0.log.push(
                LLogEntry { term: s0.current_term, value: value as int }));
            lemma_push_plain(t0, e1, c);
            lemma_replay_push_set(t0, LogField::RaftLog, LogValue::VLog(new_log_v));
            lemma_sends_between_push_non_send(t0, e1, b0);
        }
        let ghost t1 = self.log@;

        let ghost lab = ActionLabel::ClientRequest { value: value as int };
        proof {
            assert(sends_between(t1, b0, t1.len() as int) == Seq::<LRaftMessage>::empty());
            assert(replay(t1.take(b0)) == s0);
            assert(LClientRequest(s0, replay(t1), c, value as int,
                                  sends_between(t1, b0, t1.len() as int)));
            assert(label_compatible(lab, group_trigger(t1, t1.len() as int)));
            lemma_push_close(t1, lab, c);
        }
        self.log = Ghost(self.log@.push(Entry::Close(lab)));
    }

    /// Follower handles AppendEntries. The accept path closes ONE atomic
    /// action even when a step-down happens inside it: the atomic
    /// LFollowerAppendEntries's update formula references
    /// step_down_if_needed(s, ae_term) internally, so the impl's
    /// become_follower call is absorbed into the same segment -- another
    /// shape the log tolerates that direct refinement cannot.
    /// Rejections are silently dropped (see module header: the atomic
    /// spec has no reject action -- a documented spec gap).
    #[verifier::rlimit(300)]
    pub fn handle_append_entries(
        &mut self,
        ae_term: u64,
        ae_leader: u64,
        ae_prev_index: u64,
        ae_prev_term: u64,
        ae_value: u64,
        ae_has_entry: bool,
        ae_leader_commit: u64,
        Ghost(c): Ghost<LConstants>,
    ) -> (accepted: bool)
        requires
            old(self).inv(c),
            old(self).c_bound(c),
        ensures
            self.inv(c),
            self.c_bound(c),
    {
        let ghost l_entry = self.log@;
        let ghost b0 = l_entry.len() as int;
        let ghost s0 = replay(l_entry);
        proof {
            lemma_fully_closed_props(l_entry);
            assert(l_entry.take(b0) =~= l_entry);
        }

        // -- open the message group --
        let ghost m = LRaftMessage::AppendEntries {
            term: ae_term as int,
            leader: ae_leader as int,
            prev_index: ae_prev_index as int,
            prev_term: ae_prev_term as int,
            value: ae_value as int,
            has_entry: ae_has_entry,
            leader_commit: ae_leader_commit as int,
        };
        self.log = Ghost(self.log@.push(Entry::Recv(m)));
        proof {
            lemma_push_opener(l_entry, Entry::Recv(m), c);
            lemma_replay_push_passive(l_entry, Entry::Recv(m));
            lemma_sends_between_push_non_send(l_entry, Entry::Recv(m), b0);
        }
        let ghost l_recv = self.log@;

        let old_len: usize = self.raft_log.len();

        // Impl-side overflow guard for the commit-index arithmetic below;
        // dropping is a subset of the spec's behaviors.
        if old_len == usize::MAX {
            self.log = Ghost(l_entry);
            return false;
        }

        // -- rejection paths: silent drop, roll the opener back --
        if ae_term < self.current_term {
            self.log = Ghost(l_entry);
            return false;
        }
        if ae_prev_index > 0 {
            if ae_prev_index > old_len as u64 {
                self.log = Ghost(l_entry);
                return false;
            }
            let idx: usize = (ae_prev_index - 1) as usize;
            if self.raft_log[idx].term != ae_prev_term {
                self.log = Ghost(l_entry);
                return false;
            }
        }
        if ae_has_entry && ae_prev_index != old_len as u64 {
            self.log = Ghost(l_entry);
            return false;
        }

        // -- accept path: one segment, one atomic action --
        let ghost l_before_sd = self.log@;
        if ae_term > self.current_term {
            self.become_follower(ae_term);
            proof {
                let ghost g1 = l_recv.push(Entry::Set(LogField::CurrentTerm, LogValue::VInt(ae_term as int)));
                let ghost g2 = g1.push(Entry::Set(LogField::HasVoted, LogValue::VBool(false)));
                let ghost g3 = g2.push(Entry::Set(LogField::VotedFor, LogValue::VInt(0int)));
                let ghost g4 = g3.push(Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())));
                lemma_push_plain(l_recv, Entry::Set(LogField::CurrentTerm, LogValue::VInt(ae_term as int)), c);
                lemma_push_plain(g1, Entry::Set(LogField::HasVoted, LogValue::VBool(false)), c);
                lemma_push_plain(g2, Entry::Set(LogField::VotedFor, LogValue::VInt(0int)), c);
                lemma_push_plain(g3, Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())), c);
                lemma_push_plain(g4, Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)), c);
                lemma_sends_between_push_non_send(l_recv, Entry::Set(LogField::CurrentTerm, LogValue::VInt(ae_term as int)), b0);
                lemma_sends_between_push_non_send(g1, Entry::Set(LogField::HasVoted, LogValue::VBool(false)), b0);
                lemma_sends_between_push_non_send(g2, Entry::Set(LogField::VotedFor, LogValue::VInt(0int)), b0);
                lemma_sends_between_push_non_send(g3, Entry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())), b0);
                lemma_sends_between_push_non_send(g4, Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)), b0);
            }
        } else {
            // Equal term: an AppendEntries at our term means there is a
            // leader; adopt Follower without touching the vote state
            // (the spec's step_down_if_needed leaves it unchanged here).
            self.role = ExpRole::Follower;
            let ghost e_rl = Entry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower));
            self.log = Ghost(self.log@.push(e_rl));
            proof {
                lemma_push_plain(l_before_sd, e_rl, c);
                lemma_replay_push_set(l_before_sd, LogField::Role, LogValue::VRole(LServerRole::Follower));
                lemma_sends_between_push_non_send(l_before_sd, e_rl, b0);
            }
        }
        let ghost l_sd = self.log@;

        // -- append the entry --
        if ae_has_entry {
            let new_entry = ExpLogEntry { term: ae_term, value: ae_value };
            self.raft_log.push(new_entry);
            let ghost new_log_v = log_view(self.raft_log@);
            let ghost e_lg = Entry::Set(LogField::RaftLog, LogValue::VLog(new_log_v));
            self.log = Ghost(self.log@.push(e_lg));
            proof {
                assert(new_log_v =~= s0.log.push(
                    LLogEntry { term: ae_term as int, value: ae_value as int }));
                lemma_push_plain(l_sd, e_lg, c);
                lemma_replay_push_set(l_sd, LogField::RaftLog, LogValue::VLog(new_log_v));
                lemma_sends_between_push_non_send(l_sd, e_lg, b0);
            }
        }
        let ghost l_ap = self.log@;

        // -- advance commit index per the leader's word --
        let ghost l_before_ci = self.log@;
        if ae_leader_commit > self.commit_index {
            let cap: u64 = if ae_has_entry { old_len as u64 + 1 } else { old_len as u64 };
            let new_ci: u64 = if ae_leader_commit <= cap { ae_leader_commit } else { cap };
            self.commit_index = new_ci;
            let ghost e_ci = Entry::Set(LogField::CommitIndex, LogValue::VInt(new_ci as int));
            self.log = Ghost(self.log@.push(e_ci));
            proof {
                lemma_push_plain(l_before_ci, e_ci, c);
                lemma_replay_push_set(l_before_ci, LogField::CommitIndex, LogValue::VInt(new_ci as int));
                lemma_sends_between_push_non_send(l_before_ci, e_ci, b0);
            }
        }
        let ghost l_ci = self.log@;

        // -- respond --
        let ghost resp = LRaftMessage::AppendResponse {
            term: ae_term as int,
            success: true,
            match_index: if ae_has_entry { s0.log.len() as int + 1 } else { ae_prev_index as int },
            follower: c.my_id,
        };
        self.log = Ghost(self.log@.push(Entry::Send(resp)));
        proof {
            lemma_push_plain(l_ci, Entry::Send(resp), c);
            lemma_replay_push_passive(l_ci, Entry::Send(resp));
            lemma_sends_between_push_send(l_ci, resp, b0);
        }
        let ghost l_fin = self.log@;

        let ghost lab = ActionLabel::FollowerAppendEntries {
            ae_term: ae_term as int,
            ae_leader: ae_leader as int,
            ae_prev_index: ae_prev_index as int,
            ae_prev_term: ae_prev_term as int,
            ae_value: ae_value as int,
            ae_has_entry: ae_has_entry,
            ae_leader_commit: ae_leader_commit as int,
        };
        proof {
            assert(sends_between(l_fin, b0, l_fin.len() as int) =~= seq![resp]);
            assert(replay(l_fin.take(b0)) == s0);
            assert(ae_term as int >= s0.current_term);
            assert(s0.log.len() == old_len as int);
            assert(LFollowerAppendEntries(
                s0, replay(l_fin), c,
                ae_term as int, ae_leader as int, ae_prev_index as int, ae_prev_term as int,
                ae_value as int, ae_has_entry, ae_leader_commit as int,
                sends_between(l_fin, b0, l_fin.len() as int)));
            assert(label_compatible(lab, group_trigger(l_fin, l_fin.len() as int)));
            lemma_push_close(l_fin, lab, c);
        }
        self.log = Ghost(self.log@.push(Entry::Close(lab)));

        true
    }
}

} // verus!
