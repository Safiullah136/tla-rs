//! [R1, R7 2026-10-16] The bridge from the port to the worker's ghost log, which lives on the protocol
//! side (`crate::protocol::Timely::ghost_log`, over `worker.rs`): the type aliases over the port's
//! `Timestamp` (`TimelyP<T>`, `LConsts<T>`, `Entry<T>` fix the summary type to `T::Summary`), every
//! name of the instance re-exported under `gl::`, and the one piece that names the port's own records:
//! the segments of a batch of received progress messages (`recv_segs`, one `RecvUpd` per message, from
//! `Progcaster::recv`'s `RecvRec`s), with what they tell (nothing) and keep (`env_ok`).
use vstd::prelude::*;
use crate::protocol::ghost_log_core::Entry as CEntry;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::graph::Dataflow;
use crate::protocol::Timely::exchange_ext::Ext;
use crate::ports::timely::progress::timestamp::Timestamp;
use crate::ports::timely::refine::{LView, LAction, local_step, local_run, RecvRec, batch_msg, recv_views, recv_actions};
pub use crate::protocol::Timely::ghost_log::{sends_of, lemma_sends_of_push, lemma_sends_of_action_seg, lemma_sends_of_marks,
    recv_msgs_of, lemma_recv_msgs_of_push, lemma_recv_msgs_of_action_seg, lemma_recv_msgs_of_marks, LField, LMark, action_after_marks, action_seg, actions_of, env_marks_after, env_ok, fully_closed, lemma_action_after_marks_prefix, lemma_action_seg, lemma_action_seg_closed, lemma_empty_log, lemma_env_marks_keep, lemma_env_marks_refl, lemma_env_marks_trans, lemma_env_ok_action_seg, lemma_env_ok_extend, lemma_env_ok_marks, lemma_local_run_of_log, lemma_marks_keep, lemma_marks_keep_closed, lemma_marks_only_log, lemma_push_mark, lemma_rep_mark_env, lemma_told_action_seg, lemma_told_at_push, lemma_told_at_wf, lemma_told_env_marks, log_inv, marks_after, opener_of, rep_mark, replay, told_at, told_of, views_of};

/// The instance at the port's timestamps: the summary type is the trait's.
pub type TimelyP<T> = crate::protocol::Timely::ghost_log::TimelyP<T, <T as Timestamp>::Summary>;
pub type LConsts<T> = crate::protocol::Timely::ghost_log::LConsts<T, <T as Timestamp>::Summary>;
pub type Entry<T> = CEntry<TimelyP<T>>;

verus! {

// -------------------------------------------------------------------------------------------
// Receives: the segments of a batch of progress messages, as the port records them
// -------------------------------------------------------------------------------------------

/// The segments of a batch of received messages, in order: each a `RecvUpd` of the message's
/// multiset, closing at the view `recv_views` gives it.
pub open spec fn recv_segs<T: Timestamp>(log: Seq<Entry<T>>, me: int, g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>,
                                         shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>) -> Seq<Entry<T>>
    decreases recs.len(),
{
    if recs.len() == 0 {
        log
    } else {
        let r = recs.last();
        action_seg(recv_segs(log, me, g, e, v0, shape, recs.drop_last()), me,
            LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) }, recv_views(g, e, v0, shape, recs).last())
    }
}

/// The batch's segments close the log and keep it.
pub proof fn lemma_recv_segs_closed<T: Timestamp>(log: Seq<Entry<T>>, me: int, g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>,
                                                  shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>)
    requires fully_closed(log),
    ensures
        fully_closed(recv_segs(log, me, g, e, v0, shape, recs)),
        log.is_prefix_of(recv_segs(log, me, g, e, v0, shape, recs)),
    decreases recs.len(),
{
    if recs.len() > 0 {
        lemma_recv_segs_closed(log, me, g, e, v0, shape, recs.drop_last());
        let rest = recv_segs(log, me, g, e, v0, shape, recs.drop_last());
        let r = recs.last();
        lemma_action_seg_closed(rest, me, LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) }, recv_views(g, e, v0, shape, recs).last());
        let whole = recv_segs(log, me, g, e, v0, shape, recs);
        assert(log =~= whole.subrange(0, log.len() as int));
    } else {
        assert(log =~= log.subrange(0, log.len() as int));
    }
}

/// A batch of receives whose views run along its actions (`lemma_recv_run`) closes as one segment
/// each: the log stays certified and closed and replays to the last view.
pub proof fn lemma_recv_segs<T: Timestamp>(c: LConsts<T>, vinit: LView<T>, log: Seq<Entry<T>>, me: int, v0: LView<T>,
                                           shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>)
    requires
        log_inv(c, vinit, log), fully_closed(log), replay(vinit, log) == v0,
        local_run(c.g, c.e, recv_views(c.g, c.e, v0, shape, recs), recv_actions(shape, recs)),
    ensures
        log_inv(c, vinit, recv_segs(log, me, c.g, c.e, v0, shape, recs)),
        fully_closed(recv_segs(log, me, c.g, c.e, v0, shape, recs)),
        replay(vinit, recv_segs(log, me, c.g, c.e, v0, shape, recs)) == recv_views(c.g, c.e, v0, shape, recs).last(),
    decreases recs.len(),
{
    let vs = recv_views(c.g, c.e, v0, shape, recs);
    let acts = recv_actions(shape, recs);
    if recs.len() == 0 {
    } else {
        let recs0 = recs.drop_last();
        let vs0 = recv_views(c.g, c.e, v0, shape, recs0);
        let acts0 = recv_actions(shape, recs0);
        assert(vs0 =~= vs.drop_last());
        assert(acts0 =~= acts.drop_last());
        assert forall|i: int| 0 <= i < acts0.len() implies local_step(c.g, c.e, vs0[i], #[trigger] acts0[i], vs0[i + 1]) by {
            assert(acts0[i] == acts[i] && vs0[i] == vs[i] && vs0[i + 1] == vs[i + 1]);
        }
        lemma_recv_segs(c, vinit, log, me, v0, shape, recs0);
        let rest = recv_segs(log, me, c.g, c.e, v0, shape, recs0);
        let r = recs.last();
        let a = LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) };
        let n = acts.len() - 1;
        assert(acts[n] == a);
        assert(local_step(c.g, c.e, vs[n], acts[n], vs[n + 1]));
        assert(vs[n] == vs0.last());
        lemma_action_seg(c, vinit, rest, me, a, vs.last());
    }
}

/// A batch of receives tells nothing.
pub broadcast proof fn lemma_told_recv_segs<T: Timestamp>(log: Seq<Entry<T>>, me: int, g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>,
                                                        shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>, i: int)
    ensures #[trigger] told_at(recv_segs(log, me, g, e, v0, shape, recs), i) == told_at(log, i),
    decreases recs.len(),
{
    if recs.len() > 0 {
        lemma_told_recv_segs(log, me, g, e, v0, shape, recs.drop_last(), i);
        let rest = recv_segs(log, me, g, e, v0, shape, recs.drop_last());
        let r = recs.last();
        lemma_told_action_seg(rest, me, LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) }, recv_views(g, e, v0, shape, recs).last(), i);
    }
}

/// A batch of receives keeps the condition.
pub broadcast proof fn lemma_env_ok_recv_segs<T: Timestamp>(log: Seq<Entry<T>>, me: int, g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>,
                                                          shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>)
    requires env_ok(log),
    ensures #[trigger] env_ok(recv_segs(log, me, g, e, v0, shape, recs)),
    decreases recs.len(),
{
    if recs.len() > 0 {
        lemma_env_ok_recv_segs(log, me, g, e, v0, shape, recs.drop_last());
        let rest = recv_segs(log, me, g, e, v0, shape, recs.drop_last());
        let r = recs.last();
        lemma_env_ok_action_seg(rest, me, LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) }, recv_views(g, e, v0, shape, recs).last());
    }
}

/// A batch of receives sends nothing.
pub broadcast proof fn lemma_sends_of_recv_segs<T: Timestamp>(log: Seq<Entry<T>>, me: int, g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>,
                                                           shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>)
    ensures #[trigger] sends_of(recv_segs(log, me, g, e, v0, shape, recs)) == sends_of(log),
    decreases recs.len(),
{
    if recs.len() > 0 {
        lemma_sends_of_recv_segs(log, me, g, e, v0, shape, recs.drop_last());
        let rest = recv_segs(log, me, g, e, v0, shape, recs.drop_last());
        let r = recs.last();
        lemma_sends_of_action_seg(rest, me, LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) }, recv_views(g, e, v0, shape, recs).last());
    }
}

/// [IOMatch-in] A received batch as the transport's record reads it: per message, the sender, the FIFO
/// position and the spec's multiset.
pub open spec fn recs_msgs<T: Timestamp>(shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>) -> Seq<(int, int, ZMset<(int, T)>)> {
    recs.map_values(|r: RecvRec<T>| (r.from, r.seq, batch_msg(shape, r.msg)))
}

/// [IOMatch-in] A batch of receives consumes exactly its messages, in order.
pub broadcast proof fn lemma_recv_msgs_of_recv_segs<T: Timestamp>(log: Seq<Entry<T>>, me: int, g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>,
                                                              shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>)
    ensures #[trigger] recv_msgs_of(recv_segs(log, me, g, e, v0, shape, recs)) == recv_msgs_of(log) + recs_msgs(shape, recs),
    decreases recs.len(),
{
    if recs.len() > 0 {
        lemma_recv_msgs_of_recv_segs(log, me, g, e, v0, shape, recs.drop_last());
        let rest = recv_segs(log, me, g, e, v0, shape, recs.drop_last());
        let r = recs.last();
        lemma_recv_msgs_of_action_seg(rest, me, LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) }, recv_views(g, e, v0, shape, recs).last());
        assert(recs_msgs(shape, recs) =~= recs_msgs(shape, recs.drop_last()).push((r.from, r.seq, batch_msg(shape, r.msg))));
        assert(recv_msgs_of(log) + recs_msgs(shape, recs) =~= (recv_msgs_of(log) + recs_msgs(shape, recs.drop_last())).push((r.from, r.seq, batch_msg(shape, r.msg))));
    } else {
        assert(recv_msgs_of(log) + recs_msgs(shape, recs) =~= recv_msgs_of(log));
    }
}

} // verus!
