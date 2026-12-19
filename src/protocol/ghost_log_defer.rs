//! [X 2026-10-17] Deferred segments, for any protocol: an effect that happened outside the log and is
//! logged later, as a segment, after the segments logged in between. The framework's `Exchange` (§4.2)
//! in the one form the case studies use (§8.1, adaptation rule 2: libp2p-kad's routing-table maintenance,
//! applied by the table's own iterators and logged by the next entry point that touches the table).
//!
//! A segment is given by what it records (`Seg`: its opener, its writes and sends, its label), and it
//! *holds* from a state when its action does (`seg_holds`). Two segments *commute* when, from every state,
//! their writes compose either way and each holds from the state the other leaves exactly when it holds
//! from the state before (`commute`: neither reads what the other writes). Then a segment `d` logged
//! after `segs` but performed before them gives the same certificate either way (`lemma_defer`): the
//! logged order `log ++ segs ++ d` and the real order `log ++ d ++ segs` are both certified and replay to
//! the same state. What an instance owes is `commute` for its deferred segment against every segment it
//! may log in between: for kad, that a maintenance step and a table-free step are independent
//! (`Kademlia::defer`).
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, fully_closed, is_opener, is_close, is_mark};
use crate::protocol::ghost_log_local::{LocalInv, group_ok_from, seg_state_from, seg_sends, seg_trigger, seg_dsts_ok,
    lemma_group_open_from, lemma_group_set_from, lemma_group_send_from, lemma_group_close_from};
use crate::protocol::ghost_log_core::{sends_between, last_boundary, lemma_sends_between_push_send, lemma_sends_between_push_non_send};

verus! {

// -------------------------------------------------------------------------------------------
// A segment, as what it records
// -------------------------------------------------------------------------------------------

/// A closed segment: its opener, its body (writes and sends, in order), its label.
#[verifier::reject_recursive_types(P)]
pub struct Seg<P: LogProtocol> {
    pub opener: Entry<P>,
    pub body: Seq<Entry<P>>,
    pub label: P::Label,
}

/// The body holds writes and sends only.
pub open spec fn body_wf<P: LogProtocol>(body: Seq<Entry<P>>) -> bool {
    forall|i: int| 0 <= i < body.len() ==> ((#[trigger] body[i]) is Set || body[i] is Send)
}

pub open spec fn seg_wf<P: LogProtocol>(a: Seg<P>) -> bool {
    is_opener::<P>(a.opener) && body_wf::<P>(a.body)
}

/// The records of the segment.
pub open spec fn entries<P: LogProtocol>(a: Seg<P>) -> Seq<Entry<P>> {
    seq![a.opener] + a.body + seq![Entry::<P>::Close(a.label)]
}

/// The state after the segment, from `s`.
pub open spec fn seg_state<P: LogProtocol>(s: P::State, a: Seg<P>) -> P::State {
    replay_from::<P>(s, a.body)
}

/// The segment's sends.
pub open spec fn body_sends<P: LogProtocol>(body: Seq<Entry<P>>) -> Seq<P::Msg> {
    sends_between::<P>(body, 0, body.len() as int)
}

/// The segment's sends go where its label admits (the `LocalInv` routing condition, on the descriptor).
pub open spec fn seg_routed<P: LocalInv>(a: Seg<P>) -> bool {
    forall|i: int| 0 <= i < a.body.len() && (#[trigger] a.body[i]) is Send ==> P::dst_ok(a.label, Some(a.opener), a.body[i]->Send_0)
}

/// The segment holds from `s`: its action, its label's binding to its opener, its routing.
pub open spec fn seg_holds<P: LocalInv>(s: P::State, a: Seg<P>, c: P::Consts) -> bool {
    &&& P::action_holds(a.label, s, seg_state::<P>(s, a), c, body_sends::<P>(a.body))
    &&& P::label_compatible(a.label, Some(a.opener))
    &&& seg_routed::<P>(a)
}

// -------------------------------------------------------------------------------------------
// Pushing a segment onto a certified, closed log
// -------------------------------------------------------------------------------------------

/// The body's records, one by one, onto an open group.
proof fn lemma_push_body<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, body: Seq<Entry<P>>, c: P::Consts)
    requires group_ok_from::<P>(s0, log, c), body_wf::<P>(body),
    ensures
        group_ok_from::<P>(s0, log + body, c),
        replay_from::<P>(s0, log + body) == replay_from::<P>(replay_from::<P>(s0, log), body),
        seg_state_from::<P>(s0, log + body) == seg_state_from::<P>(s0, log),
        seg_sends::<P>(log + body) == seg_sends::<P>(log) + body_sends::<P>(body),
        seg_trigger::<P>(log + body) == seg_trigger::<P>(log),
        last_boundary::<P>(log + body) == last_boundary::<P>(log),
    decreases body.len(),
{
    if body.len() == 0 {
        assert(log + body =~= log);
        assert(body_sends::<P>(body) =~= Seq::<P::Msg>::empty());
        assert(seg_sends::<P>(log) + body_sends::<P>(body) =~= seg_sends::<P>(log));
    } else {
        let bp = body.drop_last();
        let e = body.last();
        assert(body_wf::<P>(bp));
        lemma_push_body::<P>(s0, log, bp, c);
        let l1 = log + bp;
        assert(log + body =~= l1.push(e));
        assert(body =~= bp.push(e));
        match e {
            Entry::<P>::Set(f, v) => {
                lemma_group_set_from::<P>(s0, l1, f, v, c);
                lemma_sends_between_push_non_send::<P>(bp, e, 0);
                assert(replay_from::<P>(replay_from::<P>(s0, log), body) == P::apply(replay_from::<P>(replay_from::<P>(s0, log), bp), f, v));
            }
            Entry::<P>::Send(d, m) => {
                lemma_group_send_from::<P>(s0, l1, d, m, c);
                lemma_sends_between_push_send::<P>(bp, d, m, 0);
                assert(seg_sends::<P>(log) + body_sends::<P>(body) =~= (seg_sends::<P>(log) + body_sends::<P>(bp)).push(m));
            }
            _ => { assert(false); }
        }
    }
}

/// A segment that holds from the end of a certified, closed log extends it.
pub proof fn lemma_push_seg<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, a: Seg<P>, c: P::Consts)
    requires group_ok_from::<P>(s0, log, c), fully_closed::<P>(log), seg_wf::<P>(a), seg_holds::<P>(replay_from::<P>(s0, log), a, c),
    ensures
        group_ok_from::<P>(s0, log + entries::<P>(a), c),
        fully_closed::<P>(log + entries::<P>(a)),
        replay_from::<P>(s0, log + entries::<P>(a)) == seg_state::<P>(replay_from::<P>(s0, log), a),
{
    let s = replay_from::<P>(s0, log);
    lemma_group_open_from::<P>(s0, log, a.opener, c);
    let l1 = log.push(a.opener);
    lemma_push_body::<P>(s0, l1, a.body, c);
    let l2 = l1 + a.body;
    assert(seg_sends::<P>(l1) + body_sends::<P>(a.body) =~= body_sends::<P>(a.body));
    assert(seg_dsts_ok::<P>(l2, a.label)) by {
        assert forall|t: int| last_boundary::<P>(l2) <= t < l2.len() && (#[trigger] l2[t]) is Send
            implies P::dst_ok(a.label, seg_trigger::<P>(l2), l2[t]->Send_0) by {
            assert(l2[t] == a.body[t - l1.len()]);
        }
    }
    lemma_group_close_from::<P>(s0, l2, a.label, c);
    assert(log + entries::<P>(a) =~= l2.push(Entry::<P>::Close(a.label)));
}

// -------------------------------------------------------------------------------------------
// Commuting segments, and the deferral
// -------------------------------------------------------------------------------------------

/// Two segments commute: from every state their writes compose either way, and each holds from the state
/// the other leaves exactly when it holds from the state before (neither reads what the other writes).
pub open spec fn commute<P: LocalInv>(a: Seg<P>, b: Seg<P>, c: P::Consts) -> bool {
    forall|s: P::State| {
        &&& #[trigger] seg_state::<P>(seg_state::<P>(s, a), b) == seg_state::<P>(seg_state::<P>(s, b), a)
        &&& (seg_holds::<P>(s, a, c) <==> seg_holds::<P>(seg_state::<P>(s, b), a, c))
        &&& (seg_holds::<P>(s, b, c) <==> seg_holds::<P>(seg_state::<P>(s, a), b, c))
    }
}

/// Two adjacent commuting segments at the end of a certified log may be exchanged: the log stays certified
/// and ends in the same state (the framework's `Exchange`, at the segment level).
pub proof fn lemma_swap_segs<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, a: Seg<P>, b: Seg<P>, c: P::Consts)
    requires
        group_ok_from::<P>(s0, log, c), fully_closed::<P>(log), seg_wf::<P>(a), seg_wf::<P>(b),
        seg_holds::<P>(replay_from::<P>(s0, log), a, c),
        seg_holds::<P>(seg_state::<P>(replay_from::<P>(s0, log), a), b, c),
        commute::<P>(a, b, c),
    ensures
        group_ok_from::<P>(s0, log + entries::<P>(b) + entries::<P>(a), c),
        fully_closed::<P>(log + entries::<P>(b) + entries::<P>(a)),
        replay_from::<P>(s0, log + entries::<P>(b) + entries::<P>(a)) == seg_state::<P>(seg_state::<P>(replay_from::<P>(s0, log), a), b),
        seg_holds::<P>(replay_from::<P>(s0, log), b, c),
        seg_holds::<P>(seg_state::<P>(replay_from::<P>(s0, log), b), a, c),
{
    let s = replay_from::<P>(s0, log);
    assert(seg_state::<P>(seg_state::<P>(s, a), b) == seg_state::<P>(seg_state::<P>(s, b), a));
    lemma_push_seg::<P>(s0, log, b, c);
    lemma_push_seg::<P>(s0, log + entries::<P>(b), a, c);
}

/// A chain of segments, each holding from the state the previous one leaves.
pub open spec fn chain_state<P: LogProtocol>(s: P::State, segs: Seq<Seg<P>>) -> P::State
    decreases segs.len(),
{
    if segs.len() == 0 { s } else { seg_state::<P>(chain_state::<P>(s, segs.drop_last()), segs.last()) }
}

pub open spec fn chain_holds<P: LocalInv>(s: P::State, segs: Seq<Seg<P>>, c: P::Consts) -> bool
    decreases segs.len(),
{
    segs.len() == 0 || (chain_holds::<P>(s, segs.drop_last(), c) && seg_wf::<P>(segs.last())
        && seg_holds::<P>(chain_state::<P>(s, segs.drop_last()), segs.last(), c))
}

/// The records of a chain.
pub open spec fn flat<P: LogProtocol>(segs: Seq<Seg<P>>) -> Seq<Entry<P>>
    decreases segs.len(),
{
    if segs.len() == 0 { Seq::<Entry<P>>::empty() } else { flat::<P>(segs.drop_last()) + entries::<P>(segs.last()) }
}

/// A chain that holds extends a certified, closed log.
pub proof fn lemma_push_chain<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, segs: Seq<Seg<P>>, c: P::Consts)
    requires group_ok_from::<P>(s0, log, c), fully_closed::<P>(log), chain_holds::<P>(replay_from::<P>(s0, log), segs, c),
    ensures
        group_ok_from::<P>(s0, log + flat::<P>(segs), c),
        fully_closed::<P>(log + flat::<P>(segs)),
        replay_from::<P>(s0, log + flat::<P>(segs)) == chain_state::<P>(replay_from::<P>(s0, log), segs),
    decreases segs.len(),
{
    if segs.len() == 0 {
        assert(log + flat::<P>(segs) =~= log);
    } else {
        lemma_push_chain::<P>(s0, log, segs.drop_last(), c);
        let l1 = log + flat::<P>(segs.drop_last());
        lemma_push_seg::<P>(s0, l1, segs.last(), c);
        assert(log + flat::<P>(segs) =~= l1 + entries::<P>(segs.last()));
    }
}

/// THE DEFERRAL. A segment `d` logged after the chain `segs` but performed before it: when `d` commutes
/// with every segment of the chain, the real order is certified too and ends in the same state.
pub proof fn lemma_defer<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, segs: Seq<Seg<P>>, d: Seg<P>, c: P::Consts)
    requires
        group_ok_from::<P>(s0, log, c), fully_closed::<P>(log),
        chain_holds::<P>(replay_from::<P>(s0, log), segs, c),
        seg_wf::<P>(d), seg_holds::<P>(chain_state::<P>(replay_from::<P>(s0, log), segs), d, c),
        forall|i: int| 0 <= i < segs.len() ==> commute::<P>(d, #[trigger] segs[i], c),
    ensures
        seg_holds::<P>(replay_from::<P>(s0, log), d, c),
        chain_holds::<P>(seg_state::<P>(replay_from::<P>(s0, log), d), segs, c),
        chain_state::<P>(seg_state::<P>(replay_from::<P>(s0, log), d), segs) == seg_state::<P>(chain_state::<P>(replay_from::<P>(s0, log), segs), d),
        group_ok_from::<P>(s0, log + entries::<P>(d) + flat::<P>(segs), c),
        fully_closed::<P>(log + entries::<P>(d) + flat::<P>(segs)),
        replay_from::<P>(s0, log + entries::<P>(d) + flat::<P>(segs))
            == seg_state::<P>(chain_state::<P>(replay_from::<P>(s0, log), segs), d),
    decreases segs.len(),
{
    let s = replay_from::<P>(s0, log);
    if segs.len() == 0 {
        assert(chain_state::<P>(s, segs) == s);
        lemma_push_seg::<P>(s0, log, d, c);
        assert(log + entries::<P>(d) + flat::<P>(segs) =~= log + entries::<P>(d));
    } else {
        let sp = segs.drop_last();
        let last = segs.last();
        let t = chain_state::<P>(s, sp);
        assert(sp.push(last) =~= segs);
        lemma_defer_step::<P>(s, sp, last, d, c);
        assert(forall|i: int| 0 <= i < sp.len() ==> commute::<P>(d, #[trigger] sp[i], c)) by {
            assert forall|i: int| 0 <= i < sp.len() implies commute::<P>(d, #[trigger] sp[i], c) by { assert(sp[i] == segs[i]); }
        }
        lemma_defer::<P>(s0, log, sp, d, c);
        let l1 = log + entries::<P>(d) + flat::<P>(sp);
        lemma_push_seg::<P>(s0, l1, last, c);
        assert(log + entries::<P>(d) + flat::<P>(segs) =~= l1 + entries::<P>(last));
    }
}

/// One step of the deferral: at the end of a chain, `d` and the last segment exchange.
proof fn lemma_defer_step<P: LocalInv>(s: P::State, sp: Seq<Seg<P>>, last: Seg<P>, d: Seg<P>, c: P::Consts)
    requires
        chain_holds::<P>(s, sp.push(last), c),
        seg_holds::<P>(chain_state::<P>(s, sp.push(last)), d, c),
        commute::<P>(d, last, c),
    ensures
        seg_holds::<P>(chain_state::<P>(s, sp), d, c),
        seg_holds::<P>(seg_state::<P>(chain_state::<P>(s, sp), d), last, c),
        seg_state::<P>(seg_state::<P>(chain_state::<P>(s, sp), d), last) == seg_state::<P>(chain_state::<P>(s, sp.push(last)), d),
{
    let t = chain_state::<P>(s, sp);
    assert(sp.push(last).drop_last() =~= sp);
    assert(chain_state::<P>(s, sp.push(last)) == seg_state::<P>(t, last));
    assert(seg_state::<P>(seg_state::<P>(t, d), last) == seg_state::<P>(seg_state::<P>(t, last), d));
    assert(seg_holds::<P>(t, d, c) <==> seg_holds::<P>(seg_state::<P>(t, last), d, c));
    assert(seg_holds::<P>(t, last, c) <==> seg_holds::<P>(seg_state::<P>(t, d), last, c));
}

} // verus!
