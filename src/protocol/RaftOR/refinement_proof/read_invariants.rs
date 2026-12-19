//! [A8] ReadIndex safety: the invariants of the leader's read queue and of
//! the read messages, and the theorem they carry -- every read the leader
//! answers is linearizable: its read index covers everything that was
//! committed anywhere when the read was requested (ReadsLinearizable), and
//! names a committed entry of the leader's term.
//!
//! The argument is raft-rs's own (etcd's ReadIndex): the leader answers a
//! read only after a quorum has echoed the read's context at its term. If
//! something beyond the read index was already committed when the read was
//! queued, a later term was already led then (the blocker); its voters had
//! reached that term and can never echo at the leader's term, so the quorum
//! of echoes and the blocker's election quorum would have to be disjoint --
//! two quorums are not.
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*};

verus! {

    /// The theorem's statement: every answered read saw everything committed
    /// when it was requested.
    pub open spec fn ReadsLinearizable(ds: RaftDistributedState) -> bool {
        forall |e: LReadyRead| #[trigger] ds.ready_reads.contains(e) ==> e.snap <= e.index
    }

    /// A pending read of leader `i` (state `s`, position `j`) is well formed:
    /// its context is unique and not yet retired, its read index is a
    /// committed entry of the leader's term (within term_commit), its
    /// acknowledgers are servers, and its records exist.
    pub open spec fn pending_read_ok(ds: RaftDistributedState, i: int, s: LState, j: int) -> bool {
        let r = s.pending_reads[j];
        let t = s.current_term;
        &&& !s.served_ctxs.contains(r.ctx)
        &&& (forall |j2: int| #![trigger s.pending_reads[j2]]
                0 <= j2 < s.pending_reads.len() && j2 != j ==> s.pending_reads[j2].ctx != r.ctx)
        // [S7, RaftOR] the read index was an entry of the leader's term when the
        // read was queued ([S8] it may since have been lost by a resume: nothing
        // after queueing relies on it); a forwarded read's is committed (its
        // answer is adopted as a commit position)
        &&& 0 < r.read_index
        // [S8] a forwarded read's index is a committed entry of the leader's term (the
        // committed log keeps it; the leader's log may lose it to a lossy resume)
        &&& (r.has_origin ==> r.read_index <= ds.term_commit[t]
                && r.read_index <= ds.commit_log.len() && ds.commit_log[r.read_index - 1].term == t)
        &&& r.acks.finite()
        &&& (forall |w: int| #[trigger] r.acks.contains(w) ==> 0 <= w < ds.num_servers)
        &&& ds.read_snaps.dom().contains((i, r.ctx))
        &&& ds.read_blocker.dom().contains((i, r.ctx))
    }

    pub open spec fn ReadsWellFormed(ds: RaftDistributedState) -> bool {
        forall |i: int, j: int| #![trigger ds.server_states[i].pending_reads[j]]
            0 <= i < ds.num_servers && ds.server_states[i].role is Leader
            && 0 <= j < ds.server_states[i].pending_reads.len()
            ==> pending_read_ok(ds, i, ds.server_states[i], j)
    }

    /// [A9] `w` may have echoed a probe of term `t` sent for a read queued
    /// with snapshot `snap` and blocker `b`: it is no voter of `b`, and it is
    /// in no quorum that certified (at a term above `t`) a configuration
    /// entry within the snapshot -- either would have put it past `t` before
    /// the read was queued.
    pub open spec fn ack_ok(ds: RaftDistributedState, t: int, snap: int, b: int, w: int) -> bool {
        &&& !ds.term_voters[b].contains(w)
        &&& (forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)]
                is_conf_entry(ds.commit_log, j) && j <= snap && ds.conf_certs[j].term > t
                ==> !ds.conf_certs[j].quorum.contains(w))
        // [S9, eager] nor in the barrier, at a term above `t`, of a committed configuration
        // entry within the snapshot that does not refine its parent (the barrier came before
        // that entry, hence before the read was queued)
        &&& (conf_eager_of(ds) ==> forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)]
                is_conf_entry(ds.commit_log, j) && j <= snap && ds.commit_log[j - 1].term > t
                && !entry_refines(ds, ds.commit_log, j)
                ==> !ds.term_barrier[ds.commit_log[j - 1].term].quorum.contains(w))
    }

    /// The read at position `j` of leader `i` has a blocker: a later term,
    /// already led when the read was queued (its election point lies within
    /// the read's snapshot), none of whose voters -- nor any member of a
    /// later term's certifying quorum within the snapshot -- has
    /// acknowledged this or any later pending read (in the queue or in
    /// flight).
    pub open spec fn read_blocked(ds: RaftDistributedState, i: int, s: LState, j: int) -> bool {
        let r = s.pending_reads[j];
        let b = ds.read_blocker[(i, r.ctx)];
        let snap = ds.read_snaps[(i, r.ctx)];
        &&& b > s.current_term
        &&& ds.term_log.dom().contains(b)
        &&& ds.term_conf_index[b] <= snap
        &&& snap <= ds.commit_log.len()
        // [S9] the blocker had committed past the snapshot (its election log is committed)
        &&& 0 < snap <= ds.term_commit[b]
        &&& (forall |m: int, w: int| #![trigger s.pending_reads[m].acks.contains(w)]
                j <= m < s.pending_reads.len() && s.pending_reads[m].acks.contains(w)
                ==> ack_ok(ds, s.current_term, snap, b, w))
        &&& (forall |p: LRaftPacket, m: int| #![trigger ds.network.contains(p), s.pending_reads[m]]
                ds.network.contains(p) && j <= m < s.pending_reads.len()
                && p.msg is AppendResponse
                && p.msg->AppendResponse_read_ctx != 0
                && p.msg->AppendResponse_term == s.current_term
                && p.msg->AppendResponse_read_ctx == s.pending_reads[m].ctx
                ==> ack_ok(ds, s.current_term, snap, b, p.msg->AppendResponse_follower))
    }

    /// Every pending read either already covers its snapshot or is blocked.
    pub open spec fn ReadsBlocked(ds: RaftDistributedState) -> bool {
        forall |i: int, j: int| #![trigger ds.server_states[i].pending_reads[j]]
            0 <= i < ds.num_servers && ds.server_states[i].role is Leader
            && 0 <= j < ds.server_states[i].pending_reads.len()
            ==> {
                let s = ds.server_states[i];
                ||| ds.read_snaps[(i, s.pending_reads[j].ctx)] <= s.pending_reads[j].read_index
                ||| read_blocked(ds, i, s, j)
            }
    }

    /// A probe (an AppendEntries carrying a read context) names a led term;
    /// while that term's leader still leads it, the probed context is one of
    /// its pending or retired reads.
    pub open spec fn ReadProbesOk(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
            ds.network.contains(p) && p.msg is AppendEntries && p.msg->AppendEntries_read_ctx != 0 ==> {
                let t = p.msg->AppendEntries_term;
                let ctx = p.msg->AppendEntries_read_ctx;
                &&& ds.term_log.dom().contains(t)
                &&& ({
                    let l = ds.server_states[ds.term_leader[t]];
                    l.role is Leader && l.current_term == t
                        ==> read_ctxs(l.pending_reads).contains(ctx) || l.served_ctxs.contains(ctx)
                })
            }
    }

    /// An echo (an AppendResponse carrying a read context) comes from a
    /// server and answers a probe of the same term and context.
    pub open spec fn ReadAcksOk(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
            ds.network.contains(p) && p.msg is AppendResponse && p.msg->AppendResponse_read_ctx != 0 ==> {
                &&& 0 <= p.msg->AppendResponse_follower < ds.num_servers
                &&& exists |q: LRaftPacket| #![trigger ds.network.contains(q)]
                        ds.network.contains(q)
                        && q.msg is AppendEntries
                        && q.msg->AppendEntries_term == p.msg->AppendResponse_term
                        && q.msg->AppendEntries_read_ctx == p.msg->AppendResponse_read_ctx
            }
    }

    /// A read answer records an answered read.
    pub open spec fn ReadRespsOk(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
            ds.network.contains(p) && p.msg is ReadIndexResp ==>
                exists |e: LReadyRead| #![trigger ds.ready_reads.contains(e)]
                    ds.ready_reads.contains(e)
                    && e.term == p.msg->ReadIndexResp_term
                    && e.tag == p.msg->ReadIndexResp_ctx
                    && e.index == p.msg->ReadIndexResp_index
                    && e.forwarded
    }

    /// Every answered read is linearizable and names an entry of its term in
    /// that term's leader log; [S7, RaftOR] a forwarded read's is committed
    /// (within that term's commit record), a local read's need not be yet
    /// (openraft's client waits for it to be applied).
    pub open spec fn ReadyReadsOk(ds: RaftDistributedState) -> bool {
        forall |e: LReadyRead| #[trigger] ds.ready_reads.contains(e) ==> {
            &&& e.snap <= e.index
            &&& ds.term_log.dom().contains(e.term)
            &&& 0 < e.index
            &&& (e.forwarded ==> 0 < e.index <= ds.commit_log.len()
                    && ds.commit_log[e.index - 1].term == e.term
                    && e.index <= ds.term_commit[e.term])
        }
    }

    pub open spec fn ReadInvariants(ds: RaftDistributedState) -> bool {
        &&& ReadsWellFormed(ds)
        &&& ReadsBlocked(ds)
        &&& ReadProbesOk(ds)
        &&& ReadAcksOk(ds)
        &&& ReadRespsOk(ds)
        &&& ReadyReadsOk(ds)
    }

    pub proof fn lemma_ready_reads_ok_implies_linearizable(ds: RaftDistributedState)
        requires ReadyReadsOk(ds),
        ensures ReadsLinearizable(ds),
    {
    }

    pub proof fn lemma_read_invariants_init(ds: RaftDistributedState)
        requires RaftDistributedInit(ds),
        ensures ReadInvariants(ds),
    {
        assert forall |i: int, j: int| #![trigger ds.server_states[i].pending_reads[j]]
            0 <= i < ds.num_servers && ds.server_states[i].role is Leader
            && 0 <= j < ds.server_states[i].pending_reads.len()
            implies pending_read_ok(ds, i, ds.server_states[i], j) by {
            assert(LInit(ds.server_states[i], ds.server_constants[i]));
        }
        assert forall |i: int, j: int| #![trigger ds.server_states[i].pending_reads[j]]
            0 <= i < ds.num_servers && ds.server_states[i].role is Leader
            && 0 <= j < ds.server_states[i].pending_reads.len()
            implies ({
                let s = ds.server_states[i];
                ||| ds.read_snaps[(i, s.pending_reads[j].ctx)] <= s.pending_reads[j].read_index
                ||| read_blocked(ds, i, s, j)
            }) by {
            assert(LInit(ds.server_states[i], ds.server_constants[i]));
        }
    }
}
