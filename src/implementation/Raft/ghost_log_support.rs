//! Support library for the ghost-log specimen: the concrete wire/state
//! types, the alpha toolkit (abstraction functions from concrete-typed
//! collections to spec collections, with their characterization and
//! cardinality lemmas), the spec-side message/label constructors, and
//! the replicator_count bridge. Nothing here mentions ExpNode; the
//! specimen file keeps only the node, its invariant, and the handlers.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::ghost_log::*;

verus! {

pub enum ExpRole {
    Follower,
    Candidate,
    Leader,
}

pub fn vec_contains(v: &Vec<u64>, x: u64) -> (b: bool)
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
    v.map_values(|e: ExpLogEntry| LLogEntry { term: e.term as int, value: e.value as int, change: LConfChange::NoChange /* [A9 TODO] */ })
}

// ---------------------------------------------------------------
// Spec-side constructors: the wire->spec casts, written once.
// ---------------------------------------------------------------

pub open spec fn rv_msg(
    term: u64, candidate_id: u64, lli: u64, llt: u64, commit: u64, commit_term: u64,
) -> LRaftMessage {
    LRaftMessage::RequestVote {
        term: term as int,
        candidate: candidate_id as int,
        last_log_index: lli as int,
        last_log_term: llt as int,
        commit: commit as int,
        commit_term: commit_term as int,
    }
}

pub open spec fn vr_msg(term: u64, granted: bool, voter: u64, commit: u64, commit_term: u64) -> LRaftMessage {
    LRaftMessage::VoteResponse {
        term: term as int,
        granted: granted,
        voter: voter as int,
        commit: commit as int,
        commit_term: commit_term as int,
    }
}

pub open spec fn ae_msg(
    term: u64, leader: u64, prev_index: u64, prev_term: u64, entry_term: u64,
    value: u64, has_entry: bool, leader_commit: u64,
) -> LRaftMessage {
    LRaftMessage::AppendEntries {
        term: term as int,
        leader: leader as int,
        prev_index: prev_index as int,
        prev_term: prev_term as int,
        entry_term: entry_term as int,
        value: value as int,
        entry_change: LConfChange::NoChange /* [A9 TODO] */,
        has_entry: has_entry,
        leader_commit: leader_commit as int,
    }
}

pub open spec fn ar_msg(term: u64, success: bool, match_index: u64, follower: u64) -> LRaftMessage {
    LRaftMessage::AppendResponse {
        term: term as int,
        success: success,
        match_index: match_index as int,
        follower: follower as int,
    }
}

/// The VoteResponse a grant must send, per the spec, from the segment's
/// start state.
pub open spec fn grant_resp(s: LState, c: LConstants, term: u64) -> LRaftMessage {
    LRaftMessage::VoteResponse {
        term: term as int,
        granted: true,
        voter: c.my_id,
        commit: 0int,
        commit_term: 0int,
    }
}

/// The RequestVote broadcast a timeout must send, per the spec.
pub open spec fn timeout_rv(s: LState, c: LConstants) -> LRaftMessage {
    LRaftMessage::RequestVote {
        term: s.current_term + 1,
        candidate: c.my_id,
        last_log_index: s.log.len() as int,
        last_log_term: if s.log.len() == 0 { 0int } else { s.log[s.log.len() - 1].term },
        commit: s.commit_index,
        commit_term: commit_term_of(s),
    }
}

/// The AppendResponse an accepted AppendEntries must send, per the spec.
pub open spec fn append_resp(s: LState, c: LConstants, ae_term: u64, ae_prev_index: u64, ae_has_entry: bool) -> LRaftMessage {
    LRaftMessage::AppendResponse {
        term: ae_term as int,
        success: true,
        match_index: if ae_has_entry { s.log.len() as int + 1 } else { ae_prev_index as int },
        follower: c.my_id,
    }
}

/// The failure AppendResponse a rejected AppendEntries must send, per the
/// spec (LRejectAppendEntries): the responder's own current term, success
/// false, match_index 0.
pub open spec fn reject_resp(s: LState, c: LConstants) -> LRaftMessage {
    LRaftMessage::AppendResponse {
        term: s.current_term,
        success: false,
        match_index: 0int,
        follower: c.my_id,
    }
}

pub open spec fn raj_label(
    ae_term: u64, ae_prev_index: u64, ae_prev_term: u64, ae_has_entry: bool,
) -> ActionLabel {
    ActionLabel::RejectAppendEntries {
        ae_term: ae_term as int,
        ae_prev_index: ae_prev_index as int,
        ae_prev_term: ae_prev_term as int,
        ae_has_entry: ae_has_entry,
    }
}

/// The refusal a rejected RequestVote must send, per LRejectVote: the
/// responder's own current term, granted false, own last-log summary.
pub open spec fn vote_reject_resp(s: LState, c: LConstants) -> LRaftMessage {
    LRaftMessage::VoteResponse {
        term: s.current_term,
        granted: false,
        voter: c.my_id,
        commit: s.commit_index,
        commit_term: commit_term_of(s),
    }
}

pub open spec fn rvj_label(term: u64, llt: u64, lli: u64, candidate_id: u64) -> ActionLabel {
    ActionLabel::RejectVote {
        candidate_term: term as int,
        candidate_last_log_term: llt as int,
        candidate_last_log_index: lli as int,
        candidate_id: candidate_id as int,
    }
}

pub open spec fn gv_label(term: u64, llt: u64, lli: u64, candidate_id: u64) -> ActionLabel {
    ActionLabel::GrantVote {
        candidate_term: term as int,
        candidate_last_log_term: llt as int,
        candidate_last_log_index: lli as int,
        candidate_id: candidate_id as int,
    }
}

pub open spec fn fae_label(
    ae_term: u64, ae_leader: u64, ae_prev_index: u64, ae_prev_term: u64,
    ae_entry_term: u64, ae_value: u64, ae_has_entry: bool, ae_leader_commit: u64,
) -> ActionLabel {
    ActionLabel::FollowerAppendEntries {
        ae_term: ae_term as int,
        ae_leader: ae_leader as int,
        ae_prev_index: ae_prev_index as int,
        ae_prev_term: ae_prev_term as int,
        ae_entry_term: ae_entry_term as int,
        ae_value: ae_value as int,
        ae_change: LConfChange::NoChange /* [A9 TODO] */,
        ae_has_entry: ae_has_entry,
        ae_leader_commit: ae_leader_commit as int,
    }
}

pub open spec fn fhb_label(ae_term: u64, ae_leader_commit: u64) -> ActionLabel {
    ActionLabel::FollowerHeartbeat {
        ae_term: ae_term as int,
        ae_leader_commit: ae_leader_commit as int,
    }
}

pub open spec fn har_label(term: u64, success: bool, match_index: u64, follower: u64) -> ActionLabel {
    ActionLabel::HandleAppendResponse {
        resp_term: term as int,
        resp_success: success,
        resp_match_index: match_index as int,
        resp_follower: follower as int,
        follower: follower,
        new_match_index: match_index,
    }
}

pub open spec fn haj_label(term: u64, success: bool, match_index: u64, follower: u64, new_next_index: u64) -> ActionLabel {
    ActionLabel::HandleAppendReject {
        resp_term: term as int,
        resp_success: success,
        resp_match_index: match_index as int,
        resp_follower: follower as int,
        follower: follower,
        new_next_index: new_next_index,
    }
}

/// Wire messages the experiment's event loop can receive.
pub enum ExpMsg {
    RequestVote {
        term: u64,
        candidate_id: u64,
        last_log_index: u64,
        last_log_term: u64,
        commit: u64,
        commit_term: u64,
    },
    VoteResponse {
        term: u64,
        granted: bool,
        voter: u64,
        commit: u64,
        commit_term: u64,
    },
    AppendEntries {
        term: u64,
        leader: u64,
        prev_index: u64,
        prev_term: u64,
        entry_term: u64,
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

/// Pushing a fresh element keeps a vote vector duplicate-free.
pub proof fn lemma_no_dup_push(v: Seq<u64>, x: u64)
    requires
        v.no_duplicates(),
        !v.contains(x),
    ensures
        v.push(x).no_duplicates(),
{
    let p = v.push(x);
    assert forall|i: int, j: int|
        0 <= i < p.len() && 0 <= j < p.len() && i != j implies p[i] != p[j]
    by {
        let n = v.len() as int;
        if i < n && j == n {
            if v[i] == x {
                assert(v.contains(x));
            }
        } else if j < n && i == n {
            if v[j] == x {
                assert(v.contains(x));
            }
        }
    }
}

/// Pushing an element inserts its image (definitional unfold).
pub proof fn lemma_votes_view_push(v: Seq<u64>, x: u64)
    ensures
        votes_view(v.push(x)) == votes_view(v).insert(x as int),
        v.push(x).len() == v.len() + 1,
{
    assert(v.push(x).drop_last() =~= v);
}

/// Inserting an already-present element changes nothing.
pub proof fn lemma_votes_view_insert_existing(v: Seq<u64>, x: u64)
    requires
        v.contains(x),
    ensures
        votes_view(v).insert(x as int) == votes_view(v),
{
    lemma_votes_view(v);
    assert(votes_view(v).insert(x as int) =~= votes_view(v));
}

/// Abstraction of a raft-log push (definitional unfold + map ext).
pub proof fn lemma_log_view_push(v: Seq<ExpLogEntry>, e: ExpLogEntry)
    ensures
        log_view(v.push(e))
            == log_view(v).push(LLogEntry { term: e.term as int, value: e.value as int, change: LConfChange::NoChange /* [A9 TODO] */ }),
{
    assert(log_view(v.push(e))
        =~= log_view(v).push(LLogEntry { term: e.term as int, value: e.value as int, change: LConfChange::NoChange /* [A9 TODO] */ }));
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
    s.config.filter(|v: int| v == c.my_id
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
        s.config == votes_view(v), // [A9] the replicators are counted over the applied configuration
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
            assert(s.config.contains(y));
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
            assert(s.config.contains(y));
        }
    }
    assert(replicator_set(s, c, idx) =~= repl_set(v, my, s.match_index, idx));
}

/// [A9] The experiment host replicates commands only: its log carries no
/// configuration entry, so every "committed configurations applied" guard
/// is vacuous.
pub proof fn lemma_log_view_no_conf(s: LState, v: Seq<ExpLogEntry>)
    requires s.log == log_view(v),
    ensures
        forall|i: int| !(#[trigger] conf_entry_at(s, i)),
        committed_confs_applied(s),
{
    assert forall|i: int| !(#[trigger] conf_entry_at(s, i)) by {
        if 1 <= i <= s.log.len() {
            assert(s.log[i - 1] == LLogEntry { term: v[i - 1].term as int, value: v[i - 1].value as int, change: LConfChange::NoChange });
        }
    }
}

/// [A9] The vote tally is inside the peers, hence inside the server set.
pub proof fn lemma_votes_view_subset(v: Seq<u64>, peers: Seq<u64>, servers: Set<int>)
    requires
        forall|x: u64| v.contains(x) ==> peers.contains(x),
        forall|x: u64| #![auto] peers.contains(x) == servers.contains(x as int),
    ensures
        votes_view(v).subset_of(servers),
        votes_view(v).intersect(servers) =~= votes_view(v),
{
    lemma_votes_view(v);
    lemma_votes_view_full(v);
    assert forall|y: int| #![auto] votes_view(v).contains(y) implies servers.contains(y) by {
        let x = choose|x: u64| y == x as int && v.contains(x);
        assert(peers.contains(x));
    }
}

} // verus!
