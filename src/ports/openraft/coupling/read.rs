//! [O4-7] The leader's reads (S7; coupling.md §2.11): the leader's blank entry, which floors the read index, and a
//! queued read as `LReadRequest`.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::read_index::{LReadRequest, read_index_ok, read_ctxs, lemma_read_ctxs_contains};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::LogIdOf;

verus! {

/// [O4-7] A new leader's blank entry as `new_leader` and `into_leader` choose it: an id of the vote's leader, either
/// this log's id at its index (the leader proposed before) or the index past the last.
pub open spec fn noop_new(st: RaftState, n: LogIdOf) -> bool {
    &&& n.leader_id == st.vote.data.leader_id
    &&& st.log_ids.at_view(n.index as int) == Some(n)
        || (st.log_ids.last_spec() matches Some(x) && n.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index))
}

/// [O4-7] A blank entry chosen by `noop_new` is in the shadow log at the current term, or at the next index.
pub proof fn lemma_noop_new(st: RaftState, n: LogIdOf)
    requires
        st.log_ids.wf(),
        st.has_room(),
        st.log_ids_agree(),
        st.gate_log(),
        noop_new(st, n),
        st.vote.data.leader_id.term > 0,
    ensures ({
        let g = st.gs.log_g@;
        &&& 1 <= n.index as int <= g.len() + 1
        &&& (n.index as int) <= g.len() ==> g[n.index as int - 1].term == st.term_view()
        &&& st.log_ids.at_view(n.index as int) == Some(n) ==> (n.index as int) <= g.len()
    }),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let l = st.log_ids;
    let g = st.gs.log_g@;
    let i = n.index as int;
    assert(keys_ascend(l.key_log_ids@));
    lemma_at_view_beyond(l);
    if l.at_view(i) == Some(n) {
        if i == 0 {
            assert(log_id_wf(st.universe(), l.at_view(0)));
        } else {
            lemma_at_view_holds(l, i);
            assert(g[i - 1].term == enc(st.universe(), l.leader_at(i).term, l.leader_at(i).node_id));
        }
    }
}

/// [O4-7] The index past the last id, at a leader at least the last id's, lies above the last id (so `become_leader`
/// appends its blank entry exactly when the blank entry is past the last id).
pub proof fn lemma_noop_past(x: LogIdOf, n: LogIdOf)
    requires
        <crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&n.leader_id, &x.leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
        n.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index),
        x.index < u64::MAX,
    ensures
        <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&x, &n) == Some(core::cmp::Ordering::Less),
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(x), &Some(n)) == Some(core::cmp::Ordering::Less),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    assert(vstd::laws_cmp::obeys_cmp::<u64>());
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
}

/// [O4-7] The read log id `max(noop, committed)` (`get_read_log_id`, `ReadLogId::new`).
pub open spec fn read_lid(n: LogIdOf, committed: Option<LogIdOf>) -> LogIdOf {
    match committed {
        None => n,
        Some(c) => if <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&n, &c) == Some(core::cmp::Ordering::Greater) { n } else { c },
    }
}

impl Engine {
    /// [O4-7] A committed id above the leader's blank entry is of the leader's own vote: its leader is at most the
    /// current term's (it is a log id of the log) and at least the blank entry's, which is the vote's. (Discharges the
    /// boundary row `handle_get_linearizer` carried since O3.)
    pub(crate) proof fn lemma_committed_above_noop(&self)
        requires self.inv(), self.leader is Some,
        ensures match self.state.io_state.apply_progress.accepted {
            None => true,
            Some(c) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &self.leader.unwrap().noop_log_id) == Some(core::cmp::Ordering::Greater)
                ==> c.leader_id == self.leader.unwrap().noop_log_id.leader_id,
        },
    {
        broadcast use vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp::<u64>());
        let n = self.leader.unwrap().noop_log_id;
        let u = self.state.universe();
        if let Some(c) = self.state.io_state.apply_progress.accepted {
            if <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &n) == Some(core::cmp::Ordering::Greater) && c.leader_id != n.leader_id {
                assert(self.state.lid_in(c));
                lemma_enc_order(u, n.leader_id.term, n.leader_id.node_id, c.leader_id.term, c.leader_id.node_id);
                assert(false);
            }
        }
    }

    /// [O4-7] The read log id names a read index S7 accepts: at least the commit, in the log, at the current term.
    pub(crate) proof fn lemma_read_index(&self)
        requires self.inv(), self.leader is Some,
        ensures read_index_ok(self.alpha(), read_lid(self.leader.unwrap().noop_log_id, self.state.io_state.apply_progress.accepted).index as int),
    {
        broadcast use vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp::<u64>());
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        self.lemma_committed_above_noop();
        let n = self.leader.unwrap().noop_log_id;
        let st = self.state;
        let u = st.universe();
        let g = st.gs.log_g@;
        let s = self.alpha();
        assert(s.log == g && s.current_term == st.term_view() && s.commit_index == st.commit_view());
        if let Some(c) = st.io_state.apply_progress.accepted {
            let ci = c.index as int;
            assert(st.lid_in(c));
            if <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&n, &c) == Some(core::cmp::Ordering::Greater) {
                // the blank entry: the commit lies at or below it
                if ci > n.index as int {
                    assert(st.log_ids.holds_index(ci));
                    assert(g[ci - 1].term == enc(u, c.leader_id.term, c.leader_id.node_id));
                    assert(g[n.index as int - 1].term <= g[ci - 1].term);
                    lemma_enc_order(u, c.leader_id.term, c.leader_id.node_id, n.leader_id.term, n.leader_id.node_id);
                    assert(c.leader_id == n.leader_id);
                    assert(false);
                }
            } else {
                // the committed id: the blank entry's or above it, so the leader's own
                crate::ports::openraft::shims::verus_glue::lemma_log_id_order(n, c);
                if c != n {
                    assert(c.leader_id == n.leader_id);
                    assert(ci >= 1);
                    assert(st.log_ids.holds_index(ci));
                    assert(g[ci - 1].term == enc(u, c.leader_id.term, c.leader_id.node_id));
                }
            }
        }
    }

    /// [O4-7] A candidate's blank entry (`establish`'s `into_leader`): its vote's, and the candidate's last log id when
    /// that is of the same leader, else the index past it.
    pub(crate) proof fn lemma_noop_of_candidate(&self, n: LogIdOf)
        requires
            self.wf(),
            self.candidate is Some,
            self.state.log_ids.last_spec() is Some,
            n.leader_id == self.candidate.unwrap().vote.leader_id,
            match self.candidate.unwrap().last_log_id {
                None => true,
                Some(x) => if x.leader_id == self.candidate.unwrap().vote.leader_id { n == x }
                    else { n.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index) },
            },
        ensures
            noop_new(self.state, n),
    {
        reveal(Engine::wf); reveal(Engine::candidate_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        assert(keys_ascend(self.state.log_ids.key_log_ids@));
        lemma_at_view_last(self.state.log_ids);
    }

    /// [O4-7] A linearizable read at the leader (`handle_get_linearizer`): `LReadRequest` with the counter as its
    /// fresh context, the read index `ri`, local (no origin), and the leader's own acknowledgement.
    pub(crate) fn ghost_read_request(&mut self, Ghost(ri): Ghost<int>)
        requires
            old(self).inv(),
            old(self).leader is Some,
            read_index_ok(old(self).alpha(), ri),
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost pre = *self;
        let ghost s = replay(self.state.glog());
        let ghost c = self.state.gc();
        let ghost ctx = self.state.gs.next_ctx_g@;
        let ghost req = LReadReq { ctx: ctx, read_index: ri, has_origin: false, origin: 0int, acks: Set::<int>::empty().insert(c.my_id) };
        let ghost reads = s.pending_reads.push(req);
        let ghost sets = seq![(LogField::PendingReads, LogValue::VReads(reads))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::ReadRequest { ctx: ctx, read_index: ri, has_origin: false, origin: 0int };
        proof {
            assert(s == pre.alpha());
            lemma_read_ctxs_contains(s.pending_reads, ctx);
            assert(!read_ctxs(s.pending_reads).contains(ctx)) by {
                if read_ctxs(s.pending_reads).contains(ctx) {
                    let j = choose|j: int| 0 <= j < s.pending_reads.len() && (#[trigger] s.pending_reads[j]).ctx == ctx;
                    assert(pre.state.gs.reads_g@[j].ctx < ctx);
                }
            }
            assert(!s.served_ctxs.contains(ctx));
            assert(sets == Seq::<(LogField, LogValue)>::empty().push((LogField::PendingReads, LogValue::VReads(reads))));
            lemma_apply_sets_empty(s);
            lemma_apply_sets_push(s, Seq::<(LogField, LogValue)>::empty(), (LogField::PendingReads, LogValue::VReads(reads)));
            assert(apply_sets(s, sets) == LState { pending_reads: reads, ..s });
            assert(LReadRequest(s, apply_sets(s, sets), c, ctx, ri, false, 0int, send_msgs(no_sends)));
            assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
        }
        self.state.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label));
        self.state.gs.reads_g = Ghost(reads);
        self.state.gs.next_ctx_g = Ghost(ctx + 1);
        proof {
            Engine::lemma_wf_ghost_only(&pre, self);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(pre, *self);
            crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c);
            assert forall|j: int| #![trigger reads[j]] 0 <= j < reads.len() implies 1 <= reads[j].ctx < ctx + 1 by {
                if j < s.pending_reads.len() { assert(reads[j] == pre.state.gs.reads_g@[j]); }
            }
        }
    }
}

} // verus!
