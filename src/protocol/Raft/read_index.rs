//! [A8] Raft atomic spec, ReadIndex part (raft-rs read_only.rs,
//! ReadOnlyOption::Safe). A separate file from raft.rs only because the
//! transpiler parses raft.rs whole and its parser takes no quantifier
//! attributes; these five actions are refinement-target only (not
//! transpiled) and join LNextAtomic in raft_refinement.rs.
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use vstd::prelude::*;

verus! {

    // ----------------------------------------------------------------------
    // [A8] Actions: ReadIndex (raft-rs read_only.rs, ReadOnlyOption::Safe)
    //
    // A read is answered with the leader's commit index at the time it was
    // requested (its read index), once a quorum has confirmed -- by echoing
    // the read's context off a heartbeat -- that the leader still led when
    // the request was pending. The leader only takes reads after it has
    // committed an entry of its own term (raft-rs commit_to_current_term),
    // so the read index names an entry of the current term.
    // Queueing a read, counting an echo and answering are three separate
    // actions (spec simplification, 2026-09-25): the answer is one general
    // rule -- a pending read whose acknowledgers are a majority of the
    // leader's CURRENT configuration is answered, together with every read
    // queued before it. raft-rs's shortcuts (a single server answers as it
    // queues; an echo that completes a quorum answers at once; a
    // configuration change re-checks the newest pending read) are all that
    // rule, taken right after the step that made it true.
    // All five are refinement-target only (not transpiled).
    // ----------------------------------------------------------------------

    /// The contexts of the pending reads (built by insertion: a finite set).
    pub open spec fn read_ctxs(reads: Seq<LReadReq>) -> Set<int>
        decreases reads.len(),
    {
        if reads.len() == 0 {
            Set::<int>::empty()
        } else {
            read_ctxs(reads.drop_last()).insert(reads.last().ctx)
        }
    }

    /// The position of the pending read with context `ctx` (the contexts of
    /// the pending reads are distinct: LReadRequest's guard).
    pub open spec fn read_pos(reads: Seq<LReadReq>, ctx: int) -> int {
        choose |j: int| 0 <= j < reads.len() && (#[trigger] reads[j]).ctx == ctx
    }

    /// `voter` acknowledged the read with context `ctx`.
    pub open spec fn read_acked(reads: Seq<LReadReq>, ctx: int, voter: int) -> Seq<LReadReq> {
        Seq::new(reads.len(), |j: int|
            if reads[j].ctx == ctx { LReadReq { acks: reads[j].acks.insert(voter), ..reads[j] } } else { reads[j] })
    }

    /// The pending read with context `ctx` has a quorum of acknowledgements.
    pub open spec fn read_quorum_reached(reads: Seq<LReadReq>, ctx: int, config: Set<int>) -> bool {
        exists |j: int| 0 <= j < reads.len() && (#[trigger] reads[j]).ctx == ctx && reads[j].acks.intersect(config).len() as int >= majority(config)
    }

    /// The answers to the reads taken off the queue: one ReadIndexResp per
    /// forwarded read, in queue order (a local read is answered to the host
    /// directly and sends nothing).
    pub open spec fn read_responses(term: int, popped: Seq<LReadReq>) -> Seq<LRaftMessage>
        decreases popped.len(),
    {
        if popped.len() == 0 {
            Seq::<LRaftMessage>::empty()
        } else {
            let r = read_responses(term, popped.drop_last());
            let last = popped.last();
            if last.has_origin {
                r.push(LRaftMessage::ReadIndexResp { term: term, ctx: last.ctx, index: last.read_index, origin: last.origin })
            } else {
                r
            }
        }
    }

    /// The queue after every read up to and including `ctx` is answered and
    /// its context retired (raft-rs ReadOnly::advance).
    pub open spec fn read_answer_ok(
        s: LState, s_: LState, c: LConstants, ctx: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let reads = s.pending_reads;
        let k = read_pos(reads, ctx);
        // the answers go to servers (the reads were forwarded by followers)
        &&& (forall |j: int| 0 <= j <= k && (#[trigger] reads[j]).has_origin ==> c.servers.contains(reads[j].origin))
        &&& s_ == (LState {
            pending_reads: reads.skip(k + 1),
            served_ctxs: s.served_ctxs.union(read_ctxs(reads.take(k + 1))),
            ..s
        })
        &&& sent_packets == read_responses(s.current_term, reads.take(k + 1))
    }

    /// raft-rs `commit_to_current_term`: the leader has committed an entry
    /// of its own term.
    pub open spec fn committed_at_current_term(s: LState) -> bool {
        s.commit_index > 0 && s.log[s.commit_index - 1].term == s.current_term
    }

    /// A read request (raft-rs MsgReadIndex at the leader: local, or forwarded
    /// by `origin`) is queued with the current commit index as its read index
    /// and the leader's own acknowledgement. A context names one read per
    /// leader term (raft-rs: the caller's contract).
    pub open spec fn LReadRequest(
        s: LState, s_: LState, c: LConstants,
        ctx: int, has_origin: bool, origin: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let req = LReadReq {
            ctx: ctx, read_index: s.commit_index, has_origin: has_origin, origin: origin,
            acks: Set::<int>::empty().insert(c.my_id),
        };
        &&& s.role is Leader
        &&& committed_at_current_term(s)
        &&& !read_ctxs(s.pending_reads).contains(ctx)
        &&& !s.served_ctxs.contains(ctx)
        &&& (has_origin ==> c.servers.contains(origin))
        &&& s_ == (LState { pending_reads: s.pending_reads.push(req), ..s })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// The leader probes a peer for a pending read (raft-rs: the heartbeat
    /// carries the context of the newest pending read, or of the read just
    /// queued).
    pub open spec fn LSendReadProbe(
        s: LState, s_: LState, c: LConstants, follower: int, ctx: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& c.servers.contains(follower)
        &&& read_ctxs(s.pending_reads).contains(ctx)
        &&& s_ == s
        &&& sent_packets == seq![LRaftMessage::ReadProbe { term: s.current_term, ctx: ctx }]
    }

    /// A peer echoes a probe of its current term (raft-rs: the heartbeat
    /// response carries the heartbeat's context); nothing changes.
    pub open spec fn LReadAck(
        s: LState, s_: LState, c: LConstants, probe_term: int, ctx: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& probe_term == s.current_term
        &&& s_ == s
        &&& sent_packets == seq![LRaftMessage::ReadAck { term: probe_term, ctx: ctx, voter: c.my_id }]
    }

    /// The leader counts an echo for a pending read at its term (raft-rs
    /// ReadOnly::recv_ack).
    pub open spec fn LReadRecvAck(
        s: LState, s_: LState, c: LConstants,
        ack_term: int, ctx: int, voter: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& ack_term == s.current_term
        &&& c.servers.contains(voter)
        &&& read_ctxs(s.pending_reads).contains(ctx)
        &&& s_ == (LState { pending_reads: read_acked(s.pending_reads, ctx, voter), ..s })
        &&& sent_packets == Seq::<LRaftMessage>::empty()
    }

    /// The leader answers the reads up to a pending one whose acknowledgers
    /// are a majority of its current configuration (raft-rs
    /// ReadOnly::advance, taken when an echo completes the quorum, when a
    /// single server queues a read, or when a configuration change shrinks
    /// the quorum).
    pub open spec fn LReadAnswer(
        s: LState, s_: LState, c: LConstants, ctx: int, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        &&& s.role is Leader
        &&& read_ctxs(s.pending_reads).contains(ctx)
        &&& read_quorum_reached(s.pending_reads, ctx, s.config)
        &&& read_answer_ok(s, s_, c, ctx, sent_packets)
    }


    // ----------------------------------------------------------------------
    // Lemmas on the read-queue helpers
    // ----------------------------------------------------------------------

    /// `read_ctxs` is the set of contexts in the queue.
    pub proof fn lemma_read_ctxs_contains(reads: Seq<LReadReq>, x: int)
        ensures read_ctxs(reads).contains(x) <==> exists |j: int| 0 <= j < reads.len() && (#[trigger] reads[j]).ctx == x,
        decreases reads.len(),
    {
        if reads.len() > 0 {
            lemma_read_ctxs_contains(reads.drop_last(), x);
            if read_ctxs(reads).contains(x) {
                if reads.last().ctx == x {
                    assert(reads[reads.len() - 1].ctx == x);
                } else {
                    let j = choose |j: int| 0 <= j < reads.drop_last().len() && (#[trigger] reads.drop_last()[j]).ctx == x;
                    assert(reads[j].ctx == x);
                }
            }
            if exists |j: int| 0 <= j < reads.len() && (#[trigger] reads[j]).ctx == x {
                let j = choose |j: int| 0 <= j < reads.len() && (#[trigger] reads[j]).ctx == x;
                if j < reads.len() - 1 {
                    assert(reads.drop_last()[j].ctx == x);
                }
            }
        }
    }

    /// The position of a context that is in the queue.
    pub proof fn lemma_read_pos(reads: Seq<LReadReq>, ctx: int)
        requires read_ctxs(reads).contains(ctx),
        ensures 0 <= read_pos(reads, ctx) < reads.len(), reads[read_pos(reads, ctx)].ctx == ctx,
    {
        lemma_read_ctxs_contains(reads, ctx);
    }

    /// With distinct contexts, the position is the only one.
    pub proof fn lemma_read_pos_unique(reads: Seq<LReadReq>, ctx: int, j: int)
        requires
            0 <= j < reads.len(), reads[j].ctx == ctx,
            forall |j2: int| #![trigger reads[j2]] 0 <= j2 < reads.len() && j2 != j ==> reads[j2].ctx != ctx,
        ensures read_ctxs(reads).contains(ctx), read_pos(reads, ctx) == j,
    {
        lemma_read_ctxs_contains(reads, ctx);
        lemma_read_pos(reads, ctx);
    }

    /// The contexts of a pushed queue.
    pub proof fn lemma_read_ctxs_push(reads: Seq<LReadReq>, r: LReadReq)
        ensures read_ctxs(reads.push(r)) == read_ctxs(reads).insert(r.ctx),
    {
        assert(reads.push(r).drop_last() =~= reads);
    }

    /// Acknowledging keeps the queue's shape.
    pub proof fn lemma_read_acked_shape(reads: Seq<LReadReq>, ctx: int, voter: int)
        ensures
            read_acked(reads, ctx, voter).len() == reads.len(),
            forall |j: int| #![trigger read_acked(reads, ctx, voter)[j]] 0 <= j < reads.len() ==> {
                let r = read_acked(reads, ctx, voter)[j];
                &&& r.ctx == reads[j].ctx
                &&& r.read_index == reads[j].read_index
                &&& r.has_origin == reads[j].has_origin
                &&& r.origin == reads[j].origin
                &&& r.acks == (if reads[j].ctx == ctx { reads[j].acks.insert(voter) } else { reads[j].acks })
            },
            read_ctxs(read_acked(reads, ctx, voter)) == read_ctxs(reads),
    {
        lemma_read_ctxs_same(reads, read_acked(reads, ctx, voter));
    }

    /// Queues with the same contexts position by position have the same context set.
    pub proof fn lemma_read_ctxs_same(a: Seq<LReadReq>, b: Seq<LReadReq>)
        requires a.len() == b.len(), forall |j: int| 0 <= j < a.len() ==> (#[trigger] a[j]).ctx == b[j].ctx,
        ensures read_ctxs(a) == read_ctxs(b),
        decreases a.len(),
    {
        if a.len() > 0 {
            assert forall |j: int| 0 <= j < a.drop_last().len() implies (#[trigger] a.drop_last()[j]).ctx == b.drop_last()[j].ctx by {
                assert(a[j].ctx == b[j].ctx);
            }
            lemma_read_ctxs_same(a.drop_last(), b.drop_last());
        }
    }

    /// The contexts of a prefix and of the rest.
    pub proof fn lemma_read_ctxs_split(reads: Seq<LReadReq>, k: int, x: int)
        requires 0 <= k <= reads.len(),
        ensures
            read_ctxs(reads.take(k)).contains(x) <==> exists |j: int| 0 <= j < k && (#[trigger] reads[j]).ctx == x,
            read_ctxs(reads.skip(k)).contains(x) <==> exists |j: int| k <= j < reads.len() && (#[trigger] reads[j]).ctx == x,
    {
        lemma_read_ctxs_contains(reads.take(k), x);
        lemma_read_ctxs_contains(reads.skip(k), x);
        if read_ctxs(reads.take(k)).contains(x) {
            let j = choose |j: int| 0 <= j < reads.take(k).len() && (#[trigger] reads.take(k)[j]).ctx == x;
            assert(reads[j].ctx == x);
        }
        if exists |j: int| 0 <= j < k && (#[trigger] reads[j]).ctx == x {
            let j = choose |j: int| 0 <= j < k && (#[trigger] reads[j]).ctx == x;
            assert(reads.take(k)[j].ctx == x);
        }
        if read_ctxs(reads.skip(k)).contains(x) {
            let j = choose |j: int| 0 <= j < reads.skip(k).len() && (#[trigger] reads.skip(k)[j]).ctx == x;
            assert(reads[j + k].ctx == x);
        }
        if exists |j: int| k <= j < reads.len() && (#[trigger] reads[j]).ctx == x {
            let j = choose |j: int| k <= j < reads.len() && (#[trigger] reads[j]).ctx == x;
            assert(reads.skip(k)[j - k].ctx == x);
        }
    }

    /// Every answer is the answer of one popped, forwarded read.
    pub proof fn lemma_read_responses_elem(term: int, popped: Seq<LReadReq>, x: int)
        requires 0 <= x < read_responses(term, popped).len(),
        ensures exists |y: int| 0 <= y < popped.len() && (#[trigger] popped[y]).has_origin
            && read_responses(term, popped)[x] == (LRaftMessage::ReadIndexResp { term: term, ctx: popped[y].ctx, index: popped[y].read_index, origin: popped[y].origin }),
        decreases popped.len(),
    {
        let r = read_responses(term, popped.drop_last());
        if x < r.len() {
            lemma_read_responses_elem(term, popped.drop_last(), x);
            let y = choose |y: int| 0 <= y < popped.drop_last().len() && (#[trigger] popped.drop_last()[y]).has_origin
                && r[x] == LRaftMessage::ReadIndexResp { term: term, ctx: popped.drop_last()[y].ctx, index: popped.drop_last()[y].read_index, origin: popped.drop_last()[y].origin };
            assert(popped[y] == popped.drop_last()[y]);
        } else {
            let y = popped.len() - 1;
            assert(popped[y].has_origin);
        }
    }

    /// Every popped, forwarded read is answered.
    pub proof fn lemma_read_responses_has(term: int, popped: Seq<LReadReq>, y: int)
        requires 0 <= y < popped.len(), popped[y].has_origin,
        ensures exists |x: int| 0 <= x < read_responses(term, popped).len()
            && #[trigger] read_responses(term, popped)[x] == (LRaftMessage::ReadIndexResp { term: term, ctx: popped[y].ctx, index: popped[y].read_index, origin: popped[y].origin }),
        decreases popped.len(),
    {
        let r = read_responses(term, popped.drop_last());
        if y < popped.len() - 1 {
            assert(popped.drop_last()[y] == popped[y]);
            lemma_read_responses_has(term, popped.drop_last(), y);
            let x = choose |x: int| 0 <= x < r.len()
                && #[trigger] r[x] == LRaftMessage::ReadIndexResp { term: term, ctx: popped[y].ctx, index: popped[y].read_index, origin: popped[y].origin };
            assert(read_responses(term, popped)[x] == r[x]);
        } else {
            let x = r.len() as int;
            assert(read_responses(term, popped)[x] == LRaftMessage::ReadIndexResp { term: term, ctx: popped[y].ctx, index: popped[y].read_index, origin: popped[y].origin });
        }
    }

    // ----------------------------------------------------------------------
    // What the read actions send
    // ----------------------------------------------------------------------

    /// [A8] Every read answer is a ReadIndexResp (what `routed_msg` lets go anywhere).
    pub proof fn lemma_read_responses_shape(term: int, popped: Seq<LReadReq>, x: int)
        requires 0 <= x < read_responses(term, popped).len(),
        ensures read_responses(term, popped)[x] is ReadIndexResp,
        decreases popped.len(),
    {
        if popped.len() > 0 {
            let r = read_responses(term, popped.drop_last());
            if x < r.len() {
                lemma_read_responses_shape(term, popped.drop_last(), x);
            }
        }
    }

    /// [A8] What a read answer sends: ReadIndexResp packets only.
    pub proof fn lemma_read_answer_sends(
        s: LState, s_: LState, c: LConstants, ctx: int, sent: Seq<LRaftMessage>, x: int,
    )
        requires LReadAnswer(s, s_, c, ctx, sent), 0 <= x < sent.len(),
        ensures sent[x] is ReadIndexResp,
    {
        let k = read_pos(s.pending_reads, ctx);
        lemma_read_responses_shape(s.current_term, s.pending_reads.take(k + 1), x);
    }

    /// [A8] Every read answer names a server as its origin (LReadRequest's
    /// guard, kept by the answer's guard).
    pub proof fn lemma_read_answer_origin(
        s: LState, s_: LState, c: LConstants, ctx: int, sent: Seq<LRaftMessage>, x: int,
    )
        requires LReadAnswer(s, s_, c, ctx, sent), 0 <= x < sent.len(),
        ensures sent[x] is ReadIndexResp, c.servers.contains(sent[x]->ReadIndexResp_origin),
    {
        let reads = s.pending_reads;
        let k = read_pos(reads, ctx);
        lemma_read_responses_elem(s.current_term, reads.take(k + 1), x);
        let y = choose |y: int| 0 <= y < reads.take(k + 1).len() && (#[trigger] reads.take(k + 1)[y]).has_origin
            && read_responses(s.current_term, reads.take(k + 1))[x] == (LRaftMessage::ReadIndexResp {
                term: s.current_term, ctx: reads.take(k + 1)[y].ctx, index: reads.take(k + 1)[y].read_index, origin: reads.take(k + 1)[y].origin });
        assert(reads.take(k + 1)[y] == reads[y]);
        assert(reads[y].has_origin);
    }

    pub proof fn lemma_read_request_origin(
        s: LState, s_: LState, c: LConstants, ctx: int, has_origin: bool, origin: int, sent: Seq<LRaftMessage>, x: int,
    )
        requires LReadRequest(s, s_, c, ctx, has_origin, origin, sent), 0 <= x < sent.len(),
        ensures sent[x] is ReadIndexResp, c.servers.contains(sent[x]->ReadIndexResp_origin),
    {
        // a request sends nothing
    }

    pub proof fn lemma_read_recv_ack_origin(
        s: LState, s_: LState, c: LConstants, ack_term: int, ctx: int, voter: int, sent: Seq<LRaftMessage>, x: int,
    )
        requires LReadRecvAck(s, s_, c, ack_term, ctx, voter, sent), 0 <= x < sent.len(),
        ensures sent[x] is ReadIndexResp, c.servers.contains(sent[x]->ReadIndexResp_origin),
    {
        // an echo count sends nothing
    }

    pub proof fn lemma_read_request_sends(
        s: LState, s_: LState, c: LConstants, ctx: int, has_origin: bool, origin: int, sent: Seq<LRaftMessage>, x: int,
    )
        requires LReadRequest(s, s_, c, ctx, has_origin, origin, sent), 0 <= x < sent.len(),
        ensures sent[x] is ReadIndexResp,
    {
    }

    pub proof fn lemma_read_recv_ack_sends(
        s: LState, s_: LState, c: LConstants, ack_term: int, ctx: int, voter: int, sent: Seq<LRaftMessage>, x: int,
    )
        requires LReadRecvAck(s, s_, c, ack_term, ctx, voter, sent), 0 <= x < sent.len(),
        ensures sent[x] is ReadIndexResp,
    {
    }
}
