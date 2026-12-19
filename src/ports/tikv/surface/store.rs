//! [T-slice] The store contract (roadmap §3.3, §3.5, §3.6 (b)): the host trait `Engine` the drivers run on. A
//! store carries its history `H` (the node log) and its applied view; a snapshot reads the applied view at one
//! effect boundary, so it is a certified prefix of `H` (`store_inv`); the write-effect event applies a batch and,
//! in the same event, appends the batch's certified segments to `H` (the trusted append, with the Couple as its
//! obligation); a completion without a write appends the segments alone; a read's snapshot appends the read's
//! segment, which the view determines (`read_log`); the receipt of an effect is evidence that the effect is in the
//! store's history. Beside its own history the store keeps the environment node's log and the schedule of the run
//! so far (`compose_bridge::store_composed`): the TSO's and the client's actions (`begin`, `snapshot_ts`,
//! `issue_commit`) and the primary's reply (`observe`) append their segments, and every append is checked by the
//! drivers against the run's state, so that the run is a behaviour of the spec at every point (acceptance point 1).
//! Declared, not implemented: a host trait in the index's sense, as `Snapshot`.

use vstd::prelude::*;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay, log_inv, fully_closed, action_seg, lemma_action_seg, local_apply, local_cert};
use crate::ports::tikv::surface::codec::{kid, is_encoded, dec_key};
use crate::ports::tikv::surface::views::{MvccView, lock_at, view_ok, is_newest_data, no_data_below, slice_of};
use crate::ports::tikv::storage::txn::Toks;
use vstd::resource::Loc;
use vstd::iset::ISet;
use crate::ports::tikv::surface::state_match::coupled;
use crate::ports::tikv::surface::couple::{mine, couple, store_facts, view_after, read_ev, read_of, read_label, lemma_read_cert, batch_held};
use crate::ports::tikv::surface::segments::extends;
use crate::ports::tikv::surface::compose_bridge::{store_composed, begun, begin_label, snapshot_label, issue_label, observe_label, decide_label, decide_fresh, decide_segs, decide_sched, read_sched};
use crate::ports::tikv::surface::couple::decided_at; // [T3b-4 step 2b]
use crate::ports::tikv::storage::kv::{Snapshot, WriteData};
use crate::ports::tikv::txn_types::{Key, Lock, LockType, TimeStamp, TsSet, ts_set_has, lock_lets_through};
use crate::ports::tikv::shims::concurrency_manager::{Fence, KeyHandleGuard, lock_min}; // [T3b-6]
use crate::ports::tikv::surface::couple::is_data_lock; // [T3b-6]
use crate::protocol::TiKV::model::Read; // [T3b-6]

verus! {

broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM] `coupled` is `view_ok` and the Couple

/// [CS-1] The paper's `LogRefines` (§4.2, "log legality") for a store: every segment of its history is closed and
/// certified, so the history replays as a legal sequence of the node's spec actions. TiKV's histories are always fully
/// closed (segments are appended at the effect, closed), so a code step and a closing proof coincide here.
pub open spec fn log_refines(cfg: TCfg, i: int, log: Seq<Entry>) -> bool {
    log_inv(cfg, i, log) && fully_closed(log)
}

/// The store's invariant: [CS-1] `LogRefines`, and the view coupled to the replay of the history (`coupled`: the paper's
/// `StateMatch` in the one format, `state_match.rs`, with its ties and the code's and the replay's own clauses), with the
/// facts the certificates read of the replayed state (`store_facts`: the paper's auxiliary invariants). The paper's
/// `IOMatch` is `io_in` / `io_out` (`ready.rs`).
pub open spec fn store_inv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView) -> bool {
    &&& log_refines(cfg, i, log)
    &&& coupled(cfg, i, v, replay(log))
    &&& store_facts(cfg, i, replay(log))
}

/// [TCH, A26's kinds] IOMatch of the storage channel over one call of a host: the write record gained nothing and
/// the engine's applied view stands, or it gained one batch and the view is that batch applied (`view_after`). With
/// `store_inv` at both ends (the view coupled to the replay of the history), the batch that crossed is the one the
/// history's new segments account for.
pub open spec fn wrote(w0: Seq<Seq<crate::ports::tikv::storage::kv::Modify>>, w1: Seq<Seq<crate::ports::tikv::storage::kv::Modify>>, v0: MvccView, v1: MvccView) -> bool {
    ||| (w1 == w0 && v1 == v0)
    ||| exists|b: Seq<crate::ports::tikv::storage::kv::Modify>| #[trigger] crate::protocol::ghost_log_io::crossed(w0, w1, seq![b]) && v1 == view_after(v0, b)
}

/// [TCH-2] The view after the recorded batches, in their order, from a starting view (the concurrent host's statement:
/// its write record is the atomic invariant's, so the relation is an invariant over the whole record, not a step's).
pub open spec fn views_after(v: MvccView, ws: Seq<Seq<crate::ports::tikv::storage::kv::Modify>>) -> MvccView
    decreases ws.len(),
{
    if ws.len() == 0 { v } else { view_after(views_after(v, ws.drop_last()), ws.last()) }
}

/// [TCH-2] One more batch crossed: the view after is that batch applied.
pub proof fn lemma_views_push(v: MvccView, ws: Seq<Seq<crate::ports::tikv::storage::kv::Modify>>, b: Seq<crate::ports::tikv::storage::kv::Modify>)
    ensures views_after(v, ws.push(b)) == view_after(views_after(v, ws), b),
{
    assert(ws.push(b).drop_last() =~= ws);
    assert(ws.push(b).last() == b);
}

/// [TCH-6, A26's kinds] A query is a projection of the replay: a snapshot with view `sv`, taken when the store's history
/// was `log`, is coupled to the replay of that history (`coupled`: the paper's StateMatch in the one format — the replayed
/// fields the view determines are the view's reading, with the ties). What a command or a reader computes from the
/// snapshot it computes from a reading of the history as it stood then.
pub open spec fn snap_of(cfg: TCfg, i: int, log: Seq<Entry>, sv: MvccView) -> bool {
    coupled(cfg, i, sv, replay(log))
}

/// [TCH-5] What a host call may do to the status cache's record: it only grows, and it grows only at a call in which a
/// batch crossed to the engine (the cache learns the statuses a successful write reports: `WriteResult.known_txn_status`,
/// which the command's certificate describes).
pub open spec fn cache_learns(c0: Seq<(TimeStamp, TimeStamp)>, c1: Seq<(TimeStamp, TimeStamp)>,
    w0: Seq<Seq<crate::ports::tikv::storage::kv::Modify>>, w1: Seq<Seq<crate::ports::tikv::storage::kv::Modify>>) -> bool {
    &&& c0.is_prefix_of(c1)
    &&& c1 != c0 ==> w1.len() > w0.len()
}

/// [TCH-5] The statuses a finished write handed to the cache: `known` when the write succeeded, nothing otherwise.
pub open spec fn cache_gain(ok: bool, known: Seq<(TimeStamp, TimeStamp)>) -> Seq<(TimeStamp, TimeStamp)> {
    if ok { known } else { Seq::empty() }
}

/// `Lock::check_ts_conflict` without bypass locks (`lock_lets_through` with an empty set): the lock does not block
/// a read at `ts`.
pub open spec fn lets_through_unbypassed(lock: Lock, key: Key, ts: TimeStamp) -> bool {
    ||| lock.ts.0 > ts.0
    ||| lock.lock_type == LockType::Lock
    ||| lock.lock_type == LockType::Pessimistic
    ||| lock.min_commit_ts.0 > ts.0
    ||| (ts.0 == u64::MAX && dec_key(key.0@) == Some(lock.primary@) && !lock.use_async_commit && !lock.use_one_pc)
}

pub proof fn lemma_lets_through_unbypassed(lock: Lock, key: Key, ts: TimeStamp, bypass: TsSet)
    requires forall|t: TimeStamp| !(#[trigger] ts_set_has(bypass, t)),
    ensures lets_through_unbypassed(lock, key, ts) == lock_lets_through(lock, key, ts, bypass, false),
{
    assert(!ts_set_has(bypass, lock.ts));
}

/// The view admits a point read of `key` at `ts`: the lock on the key, if any, lets it through, and the newest data
/// version at or below `ts` exists or there is none (the getter's two outcomes).
pub open spec fn read_admitted(v: MvccView, key: Key, ts: TimeStamp) -> bool {
    &&& (lock_at(v, key.0@) is Some ==> lets_through_unbypassed(lock_at(v, key.0@).unwrap(), key, ts))
    &&& ((exists|c: int| #[trigger] is_newest_data(v, key.0@, ts.0 as int, c)) || no_data_below(v, key.0@, ts.0 as int))
}

/// [CS-2] The paper's IOMatch, the output half, for a point read's reply: the view admits the read and the value
/// replied is the newest data version's at or below `ts` (or none) — the version whose writer the read's `ReadKey`
/// record names (`read_of`'s `newest_writer`), which the store appends at the read's snapshot (`read_snapshot`,
/// `read_log`). The replies a client reads nothing from (`Res`, the per-key results) need no record.
pub open spec fn read_out(v: MvccView, key: Key, ts: TimeStamp, r: Option<crate::ports::tikv::txn_types::Value>) -> bool {
    read_admitted(v, key, ts) && crate::ports::tikv::storage::mvcc::reader::read_value_ok(v, key.0@, ts.0 as int, false, r)
}

/// [CS-2] The paper's IOMatch, the output half, for the primary's commit status the client learns: the history gained
/// the `ObserveStatus` record (the reply that makes the commit observable to the secondaries' resolvers).
pub open spec fn status_out(cfg: TCfg, log0: Seq<Entry>, log1: Seq<Entry>, t: int) -> bool {
    log1 == action_seg(cfg, log0, observe_label(t))
}

/// [CS-3] A reply a host sent that the spec observes, with the length `at` of the store's history when it left: the
/// primary's commit status (the transaction, its commit timestamp), or a point read's (the key, the timestamp, the view
/// its snapshot read; the value replied is `read_out`'s at that view).
pub ghost enum Reply {
    Status { txn: int, cts: int, at: int },
    Read { key: Key, ts: TimeStamp, view: MvccView, at: int },
    /// [DS-W5] The result of a command whose effect recorded segments, read as the replies of the message
    /// specification those segments tell (`msg_spec::reps_after`): a prewrite's acknowledgements, a fence.
    Told { reps: ISet<crate::protocol::TiKV::msg_spec::Rep>, at: int },
}

/// [DS-W5] Segment `e` of `log` tells reply `p` of the message specification (`msg_spec::reps_after`).
pub open spec fn seg_tells(log: Seq<Entry>, e: int, p: crate::protocol::TiKV::msg_spec::Rep) -> bool {
    &&& 0 <= e < crate::protocol::ghost_log_compose::nsegs::<crate::protocol::TiKV::ghost_log::TikvP>(log)
    &&& crate::protocol::TiKV::msg_spec::reps_after(Set::empty(),
            crate::protocol::ghost_log_compose::seg_label::<crate::protocol::TiKV::ghost_log::TikvP>(log, e).action,
            crate::protocol::ghost_log_compose::seg_post_from::<crate::protocol::TiKV::ghost_log::TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), log, e)).contains(p)
}

/// [DS-W5] The replies the segments `log` has past those of `h` tell: what a step that took the history from `h` to
/// `log` may hand out as told.
pub open spec fn told_since(h: Seq<Entry>, log: Seq<Entry>) -> ISet<crate::protocol::TiKV::msg_spec::Rep> {
    ISet::new(|p: crate::protocol::TiKV::msg_spec::Rep| exists|e: int|
        crate::protocol::ghost_log_compose::nsegs::<crate::protocol::TiKV::ghost_log::TikvP>(h) <= e && #[trigger] seg_tells(log, e, p))
}

/// [DS-W5] A segment of a history tells the same in every extension of it.
pub proof fn lemma_seg_tells_extends(log: Seq<Entry>, log2: Seq<Entry>, e: int, p: crate::protocol::TiKV::msg_spec::Rep)
    requires seg_tells(log, e, p), extends(log, log2),
    ensures
        seg_tells(log2, e, p),
        crate::protocol::ghost_log_compose::seg_hi::<crate::protocol::TiKV::ghost_log::TikvP>(log2, e)
            == crate::protocol::ghost_log_compose::seg_hi::<crate::protocol::TiKV::ghost_log::TikvP>(log, e),
        crate::protocol::ghost_log_compose::seg_hi::<crate::protocol::TiKV::ghost_log::TikvP>(log, e) <= log.len(),
{
    let b = crate::protocol::ghost_log_core::boundaries::<crate::protocol::TiKV::ghost_log::TikvP>(log);
    let b2 = crate::protocol::ghost_log_core::boundaries::<crate::protocol::TiKV::ghost_log::TikvP>(log2);
    crate::ports::tikv::surface::run_model::lemma_bounds_extends(log, log2);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<crate::protocol::TiKV::ghost_log::TikvP>(log);
    crate::protocol::ghost_log_compose::lemma_boundaries_adjacent::<crate::protocol::TiKV::ghost_log::TikvP>(log, e);
    assert(b[e + 1] == b2.subrange(0, b.len() as int)[e + 1]);
    let hi = b[e + 1];
    assert(0 < hi <= log.len());
    assert(log2[hi - 1] == log[hi - 1]);
    assert(log2.take(hi) =~= log.take(hi));
}

/// [DS-W5] What a step tells is recorded in the history it left.
pub proof fn lemma_told_since_matched(h: Seq<Entry>, log: Seq<Entry>)
    ensures reply_matched(log, Reply::Told { reps: told_since(h, log), at: log.len() as int }),
{
    let reps = told_since(h, log);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<crate::protocol::TiKV::ghost_log::TikvP>(log);
    assert forall|p: crate::protocol::TiKV::msg_spec::Rep| #[trigger] reps.contains(p) implies
        exists|e: int| #[trigger] seg_tells(log, e, p)
            && crate::protocol::ghost_log_compose::seg_hi::<crate::protocol::TiKV::ghost_log::TikvP>(log, e) <= log.len() by {
        let e = choose|e: int| crate::protocol::ghost_log_compose::nsegs::<crate::protocol::TiKV::ghost_log::TikvP>(h) <= e && #[trigger] seg_tells(log, e, p);
        assert(seg_tells(log, e, p));
    }
}

/// [CS-3] A reply has its record in the history (the paper's "every outgoing message has a matching `Send` record"): a
/// status reply, the `ObserveStatus` segment closing at `at` with the commit it reports authorized there; a read reply,
/// the read's `ReadKey` segment closing at `at`.
pub open spec fn reply_matched(log: Seq<Entry>, r: Reply) -> bool {
    match r {
        Reply::Status { txn, cts, at } => 0 < at <= log.len() && log[at - 1] == Entry::Close(observe_label(txn))
            && crate::ports::tikv::surface::compose_bridge::authorized(log.take(at), txn, cts),
        Reply::Read { key, ts, view, at } => 0 < at <= log.len() && log[at - 1] == Entry::Close(read_label(view, key.0@, ts.0 as int))
            && read_admitted(view, key, ts),
        // [DS-W5] every reply it says told is told by a segment of the history as it was when the reply left
        Reply::Told { reps, at } => 0 <= at <= log.len() && forall|p: crate::protocol::TiKV::msg_spec::Rep| #[trigger] reps.contains(p) ==>
            exists|e: int| #[trigger] seg_tells(log, e, p)
                && crate::protocol::ghost_log_compose::seg_hi::<crate::protocol::TiKV::ghost_log::TikvP>(log, e) <= at,
    }
}

/// [SR] The reply interface's premise (`SchedulerTaskCallback::execute_recorded`): the result handed to the client is
/// what the reply `rep` the step recorded says. A recorded status reply says the transaction committed at `cts`; the
/// result must be exactly that status. A step that recorded no reply (`None`: an error, a prewrite's answer, a status
/// the specification does not observe) hands out any result.
pub open spec fn reply_says(pr: crate::ports::tikv::storage::ProcessResult, rep: Option<Reply>) -> bool {
    match rep {
        Some(Reply::Status { cts, .. }) =>
            pr matches crate::ports::tikv::storage::ProcessResult::TxnStatus { txn_status: crate::ports::tikv::storage::TxnStatus::Committed { commit_ts } }
                && commit_ts.0 as int == cts,
        // [TIO-4c] a command's callback never hands out a read's reply (the getter's return does)
        Some(Reply::Read { .. }) => false,
        // [DS-W5] what the step's segments told goes with the step's own result, whatever it is (the interface asks
        // that it is a successful write's: `on_write_finished`). The result itself does not spell the replies out (a
        // prewrite's result is one answer for all its keys): the client reads them from the record
        Some(Reply::Told { .. }) => true,
        None => true,
    }
}

/// [TIO-4c] What a reply interface hands to a client, as it crossed: a command's result (the callback's argument), or a
/// point read's value (the getter's return; `None` for an error).
pub ghost enum Handed {
    Result { pr: crate::ports::tikv::storage::ProcessResult },
    Value { v: Option<Option<crate::ports::tikv::txn_types::Value>> },
}

/// [TIO-4c] An entry of the send record: what crossed (`handed`, the real thing, written by the wrapper from its
/// argument) and the spec's reading of it (`rep`: `Some` for a reply the spec observes).
pub ghost struct Out {
    pub handed: Handed,
    pub rep: Option<Reply>,
}

/// [TIO-4c] The reading fits what crossed: a status reply is the result the client got (`reply_says`); a read's reply
/// is the value the getter returned, the right one at the read's view (`read_out`).
pub open spec fn out_fits(o: Out) -> bool {
    match o.handed {
        Handed::Result { pr } => reply_says(pr, o.rep),
        Handed::Value { v } => match o.rep {
            Some(Reply::Read { key, ts, view, at }) => v is Some && read_out(view, key, ts, v->Some_0),
            Some(Reply::Status { .. }) => false,
            Some(Reply::Told { .. }) => false, // [DS-W5] a getter hands out a read's reply only
            None => true,
        },
    }
}

/// [CS-3] The paper's IOMatch, the output half, over a host's replies: every one the spec observes has its record in the
/// history. [TIO-1] The record holds every reply handed to a client. [TIO-4c] With what crossed, and the reading fits it.
pub open spec fn io_out(log: Seq<Entry>, outs: Seq<Out>) -> bool {
    forall|j: int| 0 <= j < outs.len() ==> ((#[trigger] outs[j]).rep is Some ==> reply_matched(log, outs[j].rep->Some_0))
        && out_fits(outs[j])
}

/// [§8.6] How a reply of the send record is recorded in the history: one the spec observes is matched there
/// (`reply_matched`: its `ObserveStatus` or `ReadKey` record); one it does not observe (an error, a prewrite's answer)
/// has no record to have. The reading fits what crossed either way (`out_fits`).
pub open spec fn out_rec(log: Seq<Entry>) -> spec_fn(Out) -> bool {
    |o: Out| (o.rep is Some ==> reply_matched(log, o.rep->Some_0)) && out_fits(o)
}

/// [§8.6] IOMatch at a step, the send half against the history, from the lifetime form after the step (`io_out`): every
/// reply the send record gained is recorded in the history after the step (the library's `sent_among`).
pub proof fn lemma_sent_among_io_out(log: Seq<Entry>, o0: Seq<Out>, o1: Seq<Out>)
    requires io_out(log, o1), o0.is_prefix_of(o1),
    ensures crate::protocol::ghost_log_io::sent_among(o0, o1, out_rec(log)),
{
    let g = crate::protocol::ghost_log_io::gain(o0, o1);
    assert forall|k: int| 0 <= k < g.len() implies out_rec(log)(#[trigger] g[k]) by {
        assert(g[k] == o1[o0.len() + k]);
    }
}

/// [TIO-4] One reply keeps its record as the history grows.
pub proof fn lemma_reply_matched_extends(log: Seq<Entry>, log2: Seq<Entry>, r: Reply)
    requires reply_matched(log, r), crate::ports::tikv::surface::segments::extends(log, log2),
    ensures reply_matched(log2, r),
{
    match r {
        Reply::Status { txn, cts, at } => {
            assert(log2[at - 1] == log[at - 1]);
            assert(log2.take(at) =~= log.take(at));
        },
        Reply::Read { key, ts, view, at } => { assert(log2[at - 1] == log[at - 1]); },
        Reply::Told { reps, at } => {
            assert forall|p: crate::protocol::TiKV::msg_spec::Rep| #[trigger] reps.contains(p) implies
                exists|e: int| #[trigger] seg_tells(log2, e, p)
                    && crate::protocol::ghost_log_compose::seg_hi::<crate::protocol::TiKV::ghost_log::TikvP>(log2, e) <= at by {
                let e = choose|e: int| #[trigger] seg_tells(log, e, p)
                    && crate::protocol::ghost_log_compose::seg_hi::<crate::protocol::TiKV::ghost_log::TikvP>(log, e) <= at;
                lemma_seg_tells_extends(log, log2, e, p);
            }
        },
    }
}

/// [CS-3] A record stays: the history only grows (`extends`), so the replies keep their records.
pub proof fn lemma_io_out_extends(log: Seq<Entry>, log2: Seq<Entry>, outs: Seq<Out>)
    requires io_out(log, outs), crate::ports::tikv::surface::segments::extends(log, log2),
    ensures io_out(log2, outs),
{
    assert forall|j: int| 0 <= j < outs.len() implies ((#[trigger] outs[j]).rep is Some ==> reply_matched(log2, outs[j].rep->Some_0))
        && out_fits(outs[j]) by {
        if outs[j].rep is Some { lemma_reply_matched_extends(log, log2, outs[j].rep->Some_0); }
    }
}

/// [TIO-4] A reply crosses: if the spec observes it, its record is in the history; its reading fits it.
pub proof fn lemma_io_out_cross(log: Seq<Entry>, outs: Seq<Out>, x: Out)
    requires io_out(log, outs), x.rep is Some ==> reply_matched(log, x.rep->Some_0), out_fits(x),
    ensures io_out(log, outs.push(x)),
{
    assert forall|j: int| 0 <= j < outs.push(x).len() implies ((#[trigger] outs.push(x)[j]).rep is Some
        ==> reply_matched(log, outs.push(x)[j].rep->Some_0)) && out_fits(outs.push(x)[j]) by {
        if j < outs.len() { assert(outs.push(x)[j] == outs[j]); }
    }
}

/// [TIO-1] What a reply path of the scheduler hands out: the send record gained, in order, at most the reply `rep`
/// first (the path's own) and otherwise replies the spec does not observe (the errors of the commands it wakes). The
/// gain is the record's new suffix, in the library's words (`sent_gains`). [TIO-4c] Each entry is what crossed, its
/// reading fitting it.
pub open spec fn replied(o0: Seq<Out>, o1: Seq<Out>, rep: Option<Reply>) -> bool {
    &&& o0.len() <= o1.len()
    &&& crate::protocol::ghost_log_io::sent_gains(o0, o1, o1.subrange(o0.len() as int, o1.len() as int))
    &&& forall|j: int| o0.len() <= j < o1.len() ==> ((#[trigger] o1[j]).rep is None || (j == o0.len() && o1[j].rep == rep))
        && out_fits(o1[j])
}

/// [TIO-1] Nothing handed out.
pub proof fn lemma_replied_refl(o: Seq<Out>, rep: Option<Reply>)
    ensures replied(o, o, rep),
{
    assert(o + o.subrange(o.len() as int, o.len() as int) =~= o);
}

/// [TIO-1] One reply handed out through the wrapper.
pub proof fn lemma_replied_cross(o: Seq<Out>, x: Out)
    requires out_fits(x),
    ensures replied(o, o.push(x), x.rep),
{
    assert(o + o.push(x).subrange(o.len() as int, (o.len() + 1) as int) =~= o.push(x));
}

/// [TIO-1] A path's reply, then a path that hands out errors only.
pub proof fn lemma_replied_trans(a: Seq<Out>, b: Seq<Out>, c: Seq<Out>, rep: Option<Reply>, rep2: Option<Reply>)
    requires replied(a, b, rep), replied(b, c, rep2), rep2 is None || b.len() == a.len(),
    ensures replied(a, c, if b.len() == a.len() { rep2 } else { rep }),
{
    assert(b =~= a + b.subrange(a.len() as int, b.len() as int));
    assert(c =~= b + c.subrange(b.len() as int, c.len() as int));
    assert(c =~= a + c.subrange(a.len() as int, c.len() as int));
    assert forall|j: int| a.len() <= j < c.len() implies ((#[trigger] c[j]).rep is None
        || (j == a.len() && c[j].rep == (if b.len() == a.len() { rep2 } else { rep }))) && out_fits(c[j]) by {
        if j < b.len() { assert(c[j] == b[j]); }
    }
}

/// [TIO-1] The replies a path hands out keep IOMatch's output half: its own reply, if the spec observes it, has its
/// record; the rest are replies it does not observe; every reading fits what crossed.
pub proof fn lemma_io_out_replied(log: Seq<Entry>, a: Seq<Out>, b: Seq<Out>, rep: Option<Reply>)
    requires io_out(log, a), replied(a, b, rep), rep is Some ==> reply_matched(log, rep->Some_0),
    ensures io_out(log, b),
{
    assert(b =~= a + b.subrange(a.len() as int, b.len() as int));
    assert forall|j: int| 0 <= j < b.len() implies ((#[trigger] b[j]).rep is Some ==> reply_matched(log, b[j].rep->Some_0))
        && out_fits(b[j]) by {
        if j < a.len() { assert(b[j] == a[j]); }
    }
}

/// The log after a read's snapshot: the read's segment when the view admits it, else nothing (the read fails
/// with `KeyIsLocked`: a stutter).
pub open spec fn read_log(cfg: TCfg, log: Seq<Entry>, v: MvccView, key: Key, ts: TimeStamp) -> Seq<Entry> {
    if read_admitted(v, key, ts) { action_seg(cfg, log, read_label(v, key.0@, ts.0 as int)) } else { log }
}

/// The read's segment keeps the store's invariant (through `lemma_read_cert`; the witness of an empty bypass set
/// is the getter's).
pub proof fn lemma_read_log_inv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, key: Key, ts: TimeStamp, bypass: TsSet)
    requires
        store_inv(cfg, i, log, v),
        is_encoded(key.0@), mine(cfg, i, kid(key.0@)), ts.0 < u64::MAX,
        forall|t: TimeStamp| !(#[trigger] ts_set_has(bypass, t)),
    ensures
        store_inv(cfg, i, read_log(cfg, log, v, key, ts), v),
        extends(log, read_log(cfg, log, v, key, ts)),
{
    let kb = key.0@;
    let s = replay(log);
    if read_admitted(v, key, ts) {
        if lock_at(v, kb) is Some {
            lemma_lets_through_unbypassed(lock_at(v, kb).unwrap(), key, ts, bypass);
        }
        lemma_read_cert(cfg, i, v, s, key, ts, bypass);
        let a = Action::ReadKey { read: read_of(v, kb, ts.0 as int) };
        let s_ = local_apply(cfg, s, read_ev(), a);
        let label = read_label(v, kb, ts.0 as int);
        assert(local_cert(cfg, i, s, s_, label));
        lemma_action_seg(cfg, i, log, label);
        assert(replay(action_seg(cfg, log, label)) == s_);
        assert(s_.locks == s.locks && s_.installed == s.installed && s_.rollback == s.rollback);
        crate::ports::tikv::surface::segments::lemma_action_seg_extends(cfg, log, label);
    } else {
        crate::ports::tikv::surface::segments::lemma_extends_refl(log);
    }
}

/// The receipt of an effect: the history the effect produced.
pub struct Receipt {
    pub log: Seq<Entry>,
    pub view: MvccView,
}

/// The store (roadmap §3.6 (b)): a host trait. Its history and view are its specification state; the operations'
/// contracts are what the host promises and the drivers rely on.
// [T2-3] `Send + 'static` as upstream's `kv::Engine` (the scheduler's futures carry the engine's type)
pub trait Engine: Sized + Send + 'static {
    type Snap: Snapshot;

    /// The configuration and the store's index in it.
    spec fn cfg(&self) -> TCfg;
    spec fn id(&self) -> int;
    /// The history `H` (the node log).
    spec fn log(&self) -> Seq<Entry>;
    /// The applied view.
    spec fn view(&self) -> MvccView;
    /// The environment node's log (the TSO's and the clients' actions) and the schedule of the run so far.
    spec fn env(&self) -> Seq<Entry>;
    spec fn sched(&self) -> Seq<int>;
    /// [MS-1] The other stores' logs (indices 1..n-1 of the run: `run_logs`), as the host keeps them; this store's
    /// steps and the environment's leave them, the other stores' steps (`other_step`) extend one of them.
    spec fn others(&self) -> Seq<Seq<Entry>>;
    /// [T2] The location of the store's token map (roadmap §3.5; `coupling.md` §4.7–4.8): the latches' tokens are its
    /// submaps, and the store keeps every token's value equal to the applied view's slice of its hash.
    spec fn toks_id(&self) -> Loc;

    /// A snapshot: the applied view at one effect boundary (a certified prefix, with `store_inv`).
    fn snapshot(&self) -> (s: Self::Snap)
        ensures s.mvcc_view() == self.view(),
            crate::ports::tikv::surface::views::mem_ok(s.mvcc_view(), s.mem_keys()); // [PL-8] the in-memory table holds pessimistic locks alone

    /// [T2] A fresh token map: every hash's token, valued at the current view's slice. It opens a new epoch of the
    /// store's tokens (`toks_id` changes): tokens of an earlier epoch agree with nothing any more. The latches of a
    /// run are built from one such map (`Latches::new`).
    fn fresh_tokens(&mut self) -> (r: Tracked<Toks>)
        ensures
            self.log() == old(self).log(), self.others() == old(self).others(), self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(),
            self.env() == old(self).env(), self.others() == old(self).others(), self.sched() == old(self).sched(),
            r@.id() == self.toks_id(), r@@.dom() == ISet::<u64>::full(),
            forall|h: u64| #[trigger] r@@[h] == slice_of(self.view(), h);

    /// [T2] A command holding tokens reads, from them, the current view's slices of its hashes: the tokens agree with
    /// the store's authority (the trusted agreement; the host holds the token map's authority beside the applied state).
    fn agree(&self, Tracked(toks): Tracked<&Toks>)
        requires toks.id() == self.toks_id(),
        ensures forall|h: u64| toks@.dom().contains(h) ==> #[trigger] toks@[h] == slice_of(self.view(), h);

    /// [T2] The write-effect event under the latches: `write` with the tokens of every hash the batch writes
    /// (`batch_held`), which the event updates to the new view's slices. The other tokens' slices are untouched: the
    /// batch writes held hashes alone.
    fn write_held(&mut self, batch: WriteData, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>, Tracked(toks): Tracked<&mut Toks>) -> (r: Ghost<Receipt>)
        requires
            old(toks).id() == old(self).toks_id(), batch_held(batch.modifies@, old(toks)@.dom()),
            extends(old(self).log(), log2@),
            store_inv(old(self).cfg(), old(self).id(), log2@, view_after(old(self).view(), batch.modifies@)),
            store_composed(old(self).cfg(), old(self).id(), log2@, old(self).env(), old(self).others(), sched2@),
        ensures
            self.log() == log2@, self.view() == view_after(old(self).view(), batch.modifies@),
            self.cfg() == old(self).cfg(), self.id() == old(self).id(), self.env() == old(self).env(), self.others() == old(self).others(), self.sched() == sched2@,
            self.toks_id() == old(self).toks_id(),
            r@.log == log2@, r@.view == self.view(),
            toks.id() == old(toks).id(), toks@.dom() == old(toks)@.dom(),
            forall|h: u64| toks@.dom().contains(h) ==> #[trigger] toks@[h] == slice_of(self.view(), h);

    /// [PL-7] A write's proposal refused (TiKV's `async_write` finishing with an error before the write applies: the
    /// region's leader or epoch changed, the proposal dropped): the error, determined, and whether the proposal was made
    /// first (its `Proposed` event fired); the engine's state unchanged. `None`: the write goes ahead (`write_held`).
    fn proposal_refused(&mut self) -> (r: Option<(crate::ports::tikv::storage::kv::Error, bool)>)
        ensures
            r is Some ==> !crate::ports::tikv::surface::host_types::undetermined(r.unwrap().0),
            self.log() == old(self).log(), self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(),
            self.env() == old(self).env(), self.others() == old(self).others(), self.sched() == old(self).sched(),
            self.toks_id() == old(self).toks_id();

    /// [PL-8] An acquire's write into the peer's in-memory pessimistic-lock table (TiKV's
    /// `try_write_in_memory_pessimistic_locks`): when the table is writable at the request's term and epoch and the batch
    /// — pessimistic locks alone — fits its memory limits, the locks go into the table instead of Raft (`true`), the
    /// effective view and the history as `write_held`'s; otherwise nothing changes (`false`) and the batch goes through
    /// Raft.
    fn try_write_in_memory(&mut self, batch: &WriteData, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>, Tracked(toks): Tracked<&mut Toks>) -> (r: bool)
        requires
            old(toks).id() == old(self).toks_id(), batch_held(batch.modifies@, old(toks)@.dom()),
            extends(old(self).log(), log2@),
            store_inv(old(self).cfg(), old(self).id(), log2@, view_after(old(self).view(), batch.modifies@)),
            store_composed(old(self).cfg(), old(self).id(), log2@, old(self).env(), old(self).others(), sched2@),
        ensures
            r ==> self.log() == log2@ && self.view() == view_after(old(self).view(), batch.modifies@)
                && self.cfg() == old(self).cfg() && self.id() == old(self).id() && self.env() == old(self).env() && self.others() == old(self).others()
                && self.sched() == sched2@ && self.toks_id() == old(self).toks_id()
                && toks.id() == old(toks).id() && toks@.dom() == old(toks)@.dom()
                && forall|h: u64| toks@.dom().contains(h) ==> #[trigger] toks@[h] == slice_of(self.view(), h),
            !r ==> *self == *old(self) && *toks == *old(toks);

    /// [PL-8c] The peer's in-memory table's keys, in some order.
    spec fn mem_seq(&self) -> Seq<Seq<u8>>;

    /// [PL-8c] The host contract on the table (host-contract.md §1): its keys distinct, hosted here, encoded, each holding a
    /// pessimistic lock in the effective column.
    proof fn table_facts(&self)
        ensures crate::ports::tikv::surface::mem_table::table_ok(self.cfg(), self.id(), self.view(), self.mem_seq());

    /// [PL-8c] The table lost (a step-down, `clear_in_memory_pessimistic_locks`; a flashback): its locks leave the effective
    /// column with nothing written, and the history becomes the given one (its obligation: `store_inv` of it at the lost
    /// view, `store_composed`). Without tokens (the T1 interface, as `write`): it closes the tokens' epoch.
    fn lose_mem_locks(&mut self, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>)
        requires
            extends(old(self).log(), log2@),
            store_inv(old(self).cfg(), old(self).id(), log2@, crate::ports::tikv::surface::mem_table::lost_view(old(self).view(), old(self).mem_seq())),
            store_composed(old(self).cfg(), old(self).id(), log2@, old(self).env(), old(self).others(), sched2@),
        ensures
            self.log() == log2@, self.view() == crate::ports::tikv::surface::mem_table::lost_view(old(self).view(), old(self).mem_seq()),
            self.mem_seq() == Seq::<Seq<u8>>::empty(),
            self.cfg() == old(self).cfg(), self.id() == old(self).id(), self.env() == old(self).env(), self.others() == old(self).others(),
            self.sched() == sched2@;

    /// A read's snapshot: the same, and the read's segment appended to the history when the view admits the read
    /// (the read's one-step window, roadmap §3.5). [T3b-6] The read hands the store its fence token: taken at the key
    /// for its timestamp (`cm_peek_key`: `max_ts` pushed to it, the slot read), the memory lock it saw letting it
    /// through (`check_ts_conflict`); the store keeps the token with the read (`fenced`).
    fn read_snapshot(&mut self, key: &Key, ts: TimeStamp, f: Tracked<Fence>) -> (s: Self::Snap)
        requires f@.key == key.0@, f@.ts == ts.0 as int, f@.saw is Some ==> lets_through_unbypassed(f@.saw.unwrap(), *key, ts),
        ensures
            s.mvcc_view() == old(self).view(),
            crate::ports::tikv::surface::views::mem_ok(s.mvcc_view(), s.mem_keys()), // [PL-8] the in-memory table holds pessimistic locks alone
            self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(), self.env() == old(self).env(), self.others() == old(self).others(),
            self.toks_id() == old(self).toks_id(),
            self.log() == read_log(old(self).cfg(), old(self).log(), old(self).view(), *key, ts),
            self.sched() == read_sched(old(self).sched(), old(self).view(), *key, ts);

    /// [T3b-6] The manager's fence read off the store (a host contract, like the manager's `lemma_fence`): the store keeps
    /// the fence token of every read it recorded (`read_snapshot`), so for a key guard holding a published data lock
    /// every recorded read at the key is below the lock's minimum — the token is below the minimum, or it saw that lock,
    /// which then let it through, and a data lock lets a read through only above its minimum (`lets_through_unbypassed`
    /// under the read gate: `ts < u64::MAX`, no bypass set; a lock above the read's timestamp has its minimum above too).
    proof fn fenced(&self, g: &KeyHandleGuard)
        requires g.published@ is Some, is_data_lock(g.published@.unwrap()),
        ensures forall|r: Read| #[trigger] replay(self.log()).reads.contains(r) && r.key == kid(g.key@) ==> r.ts < lock_min(g.published@.unwrap());

    /// [T4d-4] The manager's fence over the protected rollbacks (a host contract as `fenced`; the user's decision of
    /// 2026-10-31, to be proved through a ghost `max_ts` later): TiKV's writers of a protected rollback (`Cleanup`,
    /// `CheckTxnStatus`, `CheckSecondaryLocks`) push `max_ts` to the rolled-back transaction first ("so that a commit never
    /// overwrites a protected rollback"), and an async lock is published with a minimum above the `max_ts` it read: no
    /// protected rollback at the guard's key stands at or above the published lock's minimum.
    proof fn rb_fenced(&self, g: &KeyHandleGuard)
        requires g.published@ is Some, g.published@.unwrap().use_async_commit,
        ensures crate::ports::tikv::surface::couple::no_protected_rb_from(self.view(), g.key@, g.published@.unwrap().min_commit_ts.0 as int);

    /// The write-effect event: the batch is applied atomically and the certified history that explains it becomes
    /// the store's (the trusted append of roadmap §3.3, with the Couple as its obligation). [T2] Without tokens: the T1
    /// drivers' interface (the latches are the host's there); it closes the tokens' epoch (`toks_id` changes), so no
    /// token agreement survives it.
    fn write(&mut self, batch: WriteData, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>) -> (r: Ghost<Receipt>)
        requires
            extends(old(self).log(), log2@),
            store_inv(old(self).cfg(), old(self).id(), log2@, view_after(old(self).view(), batch.modifies@)),
            store_composed(old(self).cfg(), old(self).id(), log2@, old(self).env(), old(self).others(), sched2@),
        ensures
            self.log() == log2@, self.view() == view_after(old(self).view(), batch.modifies@),
            self.cfg() == old(self).cfg(), self.id() == old(self).id(), self.env() == old(self).env(), self.others() == old(self).others(), self.sched() == sched2@,
            self.toks_id() != old(self).toks_id(),
            r@.log == log2@, r@.view == self.view();

    /// A completion without a write (roadmap §3.5, the second branch): the segments alone are appended.
    fn complete(&mut self, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>)
        requires
            extends(old(self).log(), log2@),
            store_inv(old(self).cfg(), old(self).id(), log2@, old(self).view()),
            store_composed(old(self).cfg(), old(self).id(), log2@, old(self).env(), old(self).others(), sched2@),
        ensures
            self.log() == log2@, self.view() == old(self).view(),
            self.cfg() == old(self).cfg(), self.id() == old(self).id(), self.env() == old(self).env(), self.others() == old(self).others(), self.sched() == sched2@,
            self.toks_id() == old(self).toks_id();

    /// The primary's reply to a commit (the status the client learns): `ObserveStatus{t}` appended to the history.
    /// [CS-3] At a store that is not the transaction's primary's home the reply carries no status the spec observes:
    /// nothing is appended (a ghost condition, as `decide_async`'s idempotence: a host replies to every commit alike).
    fn observe(&mut self, t: Ghost<int>)
        requires
            crate::protocol::TiKV::compose::tx_known(old(self).cfg(), t@),
            begun(old(self).env(), t@),
        ensures
            crate::protocol::TiKV::ghost_log::primary_home(old(self).cfg(), t@) == old(self).id() ==>
                status_out(old(self).cfg(), old(self).log(), self.log(), t@) && self.sched() == old(self).sched().push(0), // [CS-2] IOMatch's output half
            crate::protocol::TiKV::ghost_log::primary_home(old(self).cfg(), t@) != old(self).id() ==>
                self.log() == old(self).log() && self.sched() == old(self).sched(),
            self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(), self.env() == old(self).env(), self.others() == old(self).others(),
            self.toks_id() == old(self).toks_id();

    /// [T3b-4 step 2] The async commit's decision (the client's or the resolver's, once every key's prewrite replied
    /// with its minimum): `DecideAsync{t, ts}` appended to the primary's history, `ts` the maximum of the minima.
    /// The premises are the client's aggregate of the replies (every key of `t` locked by `t` with a minimum at most
    /// `ts`, one equal to it) and the floor; the composition checks them against the composed state.
    /// [step 2b] Idempotent: already decided at `ts` (a second decider computed the same maximum), nothing is recorded.
    fn decide_async(&mut self, t: Ghost<int>, ts: Ghost<int>)
        requires
            crate::protocol::TiKV::compose::tx_known(old(self).cfg(), t@), crate::protocol::TiKV::ghost_log::primary_home(old(self).cfg(), t@) == old(self).id(),
            begun(old(self).env(), t@),
            decided_at(replay(old(self).log()), t@, ts@) || decide_fresh(old(self).cfg(), old(self).log(), old(self).env(), t@, ts@),
        ensures
            self.log() == decide_segs(old(self).cfg(), old(self).log(), t@, ts@), self.sched() == decide_sched(old(self).log(), old(self).sched(), t@, ts@),
            self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(), self.env() == old(self).env(), self.others() == old(self).others(),
            self.toks_id() == old(self).toks_id();

    /// The TSO begins transaction `t` (its start timestamp, above the clock): `Begin{t}` on the environment's log.
    fn begin(&mut self, t: Ghost<int>)
        requires old(self).cfg().c.dom().contains(t@), t@ > replay(old(self).env()).clock, t@ > replay(old(self).env()).safe_point, // [GC]
        ensures
            self.env() == action_seg(old(self).cfg(), old(self).env(), begin_label(t@)), self.sched() == old(self).sched().push(old(self).cfg().n),
            self.log() == old(self).log(), self.others() == old(self).others(), self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(),
            self.toks_id() == old(self).toks_id();

    /// The TSO issues a read timestamp: `Snapshot{ts}` on the environment's log.
    fn snapshot_ts(&mut self, ts: Ghost<int>)
        requires ts@ > replay(old(self).env()).clock, ts@ > replay(old(self).env()).safe_point, // [GC] P-GC2
        ensures
            self.env() == action_seg(old(self).cfg(), old(self).env(), snapshot_label(ts@)), self.sched() == old(self).sched().push(old(self).cfg().n),
            self.log() == old(self).log(), self.others() == old(self).others(), self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(),
            self.toks_id() == old(self).toks_id();

    /// The TSO issues `t`'s commit timestamp (the client asked once every key of `t` was prewritten):
    /// `IssueCommit{t, ts}` on the environment's log, with the claims the composition checks.
    fn issue_commit(&mut self, t: Ghost<int>, ts: Ghost<int>)
        requires
            old(self).cfg().c.dom().contains(t@), ts@ > replay(old(self).env()).clock,
            begun(old(self).env(), t@), ts@ >= replay(old(self).env()).initial_floor[t@],
            !replay(old(self).env()).tickets.dom().contains(t@), !replay(old(self).env()).cancelled.contains(t@),
            // [MS-1b] the client's claims at the stores, by home (`issue_premises`: pending and unpushed at the primary's
            // store, every key locked by `t` at its home, no async lock, [T4c-H3h] a pessimistic transaction's conversion claim)
            crate::ports::tikv::surface::compose_bridge::issue_premises(old(self).cfg(), old(self).id(), old(self).log(), old(self).env(), old(self).others(), t@, ts@),
        ensures
            // [T4c-H3h] the label by the transaction's kind (the classic one for an optimistic transaction)
            self.env() == action_seg(old(self).cfg(), old(self).env(),
                crate::ports::tikv::surface::compose_bridge::issue_label_c(old(self).cfg(), t@, ts@)), self.sched() == old(self).sched().push(old(self).cfg().n),
            self.log() == old(self).log(), self.others() == old(self).others(), self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(),
            self.toks_id() == old(self).toks_id();

    /// [MS-3] Another store's step, relayed by the host (the cluster): store `j`'s verified instance appended a certified
    /// segment with its evidence to its history (`other_step_ok`). The other stores' logs gain it and the schedule its
    /// position; this store's state is untouched.
    fn other_step(&mut self, j: Ghost<int>, label: Ghost<crate::protocol::TiKV::ghost_log::TLabel>)
        requires crate::ports::tikv::surface::compose_bridge::other_step_ok(old(self).cfg(), old(self).id(), old(self).log(), old(self).env(), old(self).others(), old(self).sched(), j@, label@),
        ensures
            self.others() == crate::ports::tikv::surface::compose_bridge::others_after(old(self).cfg(), old(self).id(), old(self).others(), j@, label@),
            self.sched() == old(self).sched().push(crate::ports::tikv::surface::compose_bridge::idx_pos(old(self).cfg(), old(self).id(), j@)),
            self.log() == old(self).log(), self.view() == old(self).view(), self.env() == old(self).env(),
            self.cfg() == old(self).cfg(), self.id() == old(self).id(), self.toks_id() == old(self).toks_id();

    /// The receipt (the `on_applied` callback): evidence that the effect is in the store's history.
    fn applied(&self, r: Ghost<Receipt>)
        ensures extends(r@.log, self.log());

    /// [T2-3] The scheduler's pre-check of a write's context (upstream `Engine::precheck_write_with_ctx`: the region
    /// epoch and leadership): a host decision, no specification.
    fn precheck_write_with_ctx(&self, ctx: &crate::ports::tikv::shims::kvproto::kvrpcpb::Context) -> crate::ports::tikv::storage::kv::Result<()>;
}

} // verus!
