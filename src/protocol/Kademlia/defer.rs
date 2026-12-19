//! [K3-11 2026-10-17] The deferred routing-table maintenance as an instance of the library's deferral
//! (`ghost_log_defer`, the framework's `Exchange` at the segment level). The table's own iterators apply a
//! bucket's pending candidate when the application walks the table; the port logs that step later, at the
//! next entry point that touches the table (`catch_up`, `coupling.md` §8.1 rule 2), after the segments it
//! logged in between. What makes the two orders the same certificate: a maintenance step and a table-free
//! step are independent. A table-free step (`table_free`: everything but the four steps that read the
//! table through `closest_reply` / `in_table` and the nine routing steps) neither reads nor writes `table`
//! or `manual` (`lemma_free_frame`); a routing step reads and writes nothing else (`lemma_table_frame`).
//! Hence `lemma_maint_commutes`, and `theorem_deferred_maintenance`.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::routing::*;
use super::ghost_log::{KadNodeP, Entry, Field, KadLabel};
use crate::protocol::ghost_log_core::{replay_from, fully_closed};
use crate::protocol::ghost_log_local::group_ok_from;
use crate::protocol::ghost_log_defer::{Seg, seg_state, seg_holds, body_sends, commute, seg_wf, chain_holds, chain_state, entries, flat, lemma_defer};

verus! {

/// A routing-table step: the `_` arm of `node_step` (`routing_step`).
pub open spec fn table_step(step: Step) -> bool {
    match step {
        Step::Insert { .. } | Step::ManualInsert { .. } | Step::SetPending { .. } | Step::ApplyPending { .. }
        | Step::JoinPending { .. } | Step::DropPending { .. } | Step::UpdateStatus { .. } | Step::UpdatePendingStatus { .. }
        | Step::RemoveEntry { .. } => true,
        _ => false,
    }
}

/// A step that neither reads nor writes the routing table: not a routing step, and not one of the four that read
/// the table (`closest_reply`: the three replies with closer peers; `in_table`: a lookup's seed).
pub open spec fn table_free(step: Step) -> bool {
    match step {
        Step::ServeGet { .. } | Step::ServeGetProviders { .. } | Step::ServeFindNode { .. } | Step::Seed { .. } => false,
        _ => !table_step(step),
    }
}

/// `t` is `s` with another routing table (and manual set).
pub open spec fn same_but_table(s: Node, t: Node) -> bool {
    t == (Node { table: t.table, manual: t.manual, ..s })
}

/// `t` is `s` on the routing table, the manual set and the identity.
pub open spec fn same_table(s: Node, t: Node) -> bool {
    t.table == s.table && t.manual == s.manual && t.id == s.id
}

/// A table-free step holds from `t` as from `s`, writing the same non-table fields and leaving the table as it finds it.
pub proof fn lemma_free_frame(c: Config, now: nat, s: Node, t: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step)
    requires table_free(step), same_but_table(s, t), s2.table == s.table, s2.manual == s.manual,
    ensures node_step(c, now, s, s2, recv, sent, step) <==> node_step(c, now, t, Node { table: t.table, manual: t.manual, ..s2 }, recv, sent, step),
{
    let t2 = Node { table: t.table, manual: t.manual, ..s2 };
    assert(t.id == s.id && t.store == s.store && t.providers == s.providers && t.provided == s.provided && t.next_seq == s.next_seq
        && t.pending == s.pending && t.issued == s.issued && t.next_query == s.next_query && t.queries == s.queries && t.outputs == s.outputs);
}

/// A routing step holds from `t` as from `s` when they agree on the table, the manual set and the identity, writing the
/// same table and manual set and leaving the other fields as it finds them.
pub proof fn lemma_table_frame(c: Config, now: nat, s: Node, t: Node, s2: Node, step: Step)
    requires table_step(step), same_table(s, t), s2 == (Node { table: s2.table, manual: s2.manual, ..s }),
    ensures node_step(c, now, s, s2, None, Set::<Packet>::empty(), step)
        <==> node_step(c, now, t, Node { table: s2.table, manual: s2.manual, ..t }, None, Set::<Packet>::empty(), step),
{
    let t2 = Node { table: s2.table, manual: s2.manual, ..t };
    assert(!consumes(step));
    assert forall|b: nat| #[trigger] bkt(t, b) == bkt(s, b) by {}
    assert forall|p: PeerId| #[trigger] known(t, p) == known(s, p) by {}
}

// -------------------------------------------------------------------------------------------
// The segments
// -------------------------------------------------------------------------------------------

/// A maintenance segment: a tick, one write of the table, a routing step consuming nothing.
pub open spec fn maint_seg(d: Seg<KadNodeP>) -> bool {
    &&& d.opener == Entry::Tick
    &&& d.body.len() == 1 && (d.body[0] matches Entry::Set(Field::Table(_), _))
    &&& table_step(d.label.step) && d.label.recv is None
}

/// A table-free segment: a table-free step whose writes touch neither `table` nor `manual`.
pub open spec fn free_seg(b: Seg<KadNodeP>) -> bool {
    &&& seg_wf::<KadNodeP>(b)
    &&& table_free(b.label.step)
    &&& forall|i: int| 0 <= i < b.body.len() ==> !((#[trigger] b.body[i]) matches Entry::Set(Field::Table(_), _))
        && !(b.body[i] matches Entry::Set(Field::Manual(_), _))
}

/// Table-free writes replay the same from `t` as from `s`, and leave the table as it was.
proof fn lemma_free_body_frame(s: Node, t: Node, body: Seq<Entry>)
    requires same_but_table(s, t),
        forall|i: int| 0 <= i < body.len() ==> ((#[trigger] body[i]) is Set || body[i] is Send)
            && !(body[i] matches Entry::Set(Field::Table(_), _)) && !(body[i] matches Entry::Set(Field::Manual(_), _)),
    ensures
        replay_from::<KadNodeP>(s, body).table == s.table, replay_from::<KadNodeP>(s, body).manual == s.manual,
        replay_from::<KadNodeP>(s, body).id == s.id,
        replay_from::<KadNodeP>(t, body) == (Node { table: t.table, manual: t.manual, ..replay_from::<KadNodeP>(s, body) }),
    decreases body.len(),
{
    if body.len() > 0 {
        let bp = body.drop_last();
        lemma_free_body_frame(s, t, bp);
        let rs = replay_from::<KadNodeP>(s, bp);
        let rt = replay_from::<KadNodeP>(t, bp);
        match body.last() {
            Entry::Set(f, _) => {
                assert(replay_from::<KadNodeP>(s, body) == super::ghost_log::apply_set(rs, f));
                assert(replay_from::<KadNodeP>(t, body) == super::ghost_log::apply_set(rt, f));
            }
            _ => {}
        }
    }
}

/// A maintenance segment and a table-free segment commute: the library's condition, from the two frames.
pub proof fn lemma_maint_commutes(c: Config, d: Seg<KadNodeP>, b: Seg<KadNodeP>)
    requires maint_seg(d), free_seg(b),
    ensures commute::<KadNodeP>(d, b, c),
{
    let tb = d.body[0]->Set_0->Table_0;
    assert forall|s: Node| {
        &&& #[trigger] seg_state::<KadNodeP>(seg_state::<KadNodeP>(s, d), b) == seg_state::<KadNodeP>(seg_state::<KadNodeP>(s, b), d)
        &&& (seg_holds::<KadNodeP>(s, d, c) <==> seg_holds::<KadNodeP>(seg_state::<KadNodeP>(s, b), d, c))
        &&& (seg_holds::<KadNodeP>(s, b, c) <==> seg_holds::<KadNodeP>(seg_state::<KadNodeP>(s, d), b, c))
    } by {
        // the maintenance writes the table and nothing else: its one record is `Set(Table(tb))`
        let e0 = d.body[0];
        match e0 {
            Entry::Set(Field::Table(x), v) => { assert(x == tb); assert(e0 == Entry::Set(Field::Table(tb), ())); }
            _ => { assert(false); }
        }
        assert(d.body.drop_last() =~= Seq::<Entry>::empty());
        assert(d.body.last() == e0);
        let sd = seg_state::<KadNodeP>(s, d);
        assert(sd == (Node { table: tb, ..s })) by {
            assert(replay_from::<KadNodeP>(s, d.body) == <KadNodeP as crate::protocol::ghost_log_core::LogProtocol>::apply(replay_from::<KadNodeP>(s, d.body.drop_last()), Field::Table(tb), ()));
        }
        let sb = seg_state::<KadNodeP>(s, b);
        lemma_free_body_frame(s, sd, b.body);
        // (i) the states
        assert(seg_state::<KadNodeP>(sd, b) == (Node { table: tb, manual: s.manual, ..sb }));
        assert(seg_state::<KadNodeP>(sb, d) == (Node { table: tb, ..sb })) by {
            assert(replay_from::<KadNodeP>(sb, d.body) == <KadNodeP as crate::protocol::ghost_log_core::LogProtocol>::apply(replay_from::<KadNodeP>(sb, d.body.drop_last()), Field::Table(tb), ()));
        }
        assert(sb.manual == s.manual && sb.table == s.table && sb.id == s.id);
        // (ii) the maintenance holds from `s` as from `sb`: a routing step reads only the table
        assert(crate::protocol::ghost_log_core::sends_between::<KadNodeP>(d.body, 0, 0) == Seq::<Packet>::empty());
        assert(body_sends::<KadNodeP>(d.body) == crate::protocol::ghost_log_core::sends_between::<KadNodeP>(d.body, 0, 1));
        assert(body_sends::<KadNodeP>(d.body) =~= Seq::<Packet>::empty());
        body_sends::<KadNodeP>(d.body).to_set_ensures();
        assert(body_sends::<KadNodeP>(d.body).to_set() =~= Set::<Packet>::empty());
        lemma_table_frame(c, d.label.now, s, sb, sd, d.label.step);
        assert(seg_state::<KadNodeP>(sb, d) == (Node { table: sd.table, manual: sd.manual, ..sb }));
        // (iii) the free step holds from `s` as from `sd`: it reads nothing of the table
        lemma_free_frame(c, b.label.now, s, sd, sb, b.label.recv, body_sends::<KadNodeP>(b.body).to_set(), b.label.step);
    }
}

/// THE RULE AT KAD: a maintenance segment logged after table-free segments it preceded gives the same certificate as the
/// real order, and the same state (`ghost_log_defer::lemma_defer` with `lemma_maint_commutes`). The port's discipline,
/// that an entry point touching the table catches up first, is what keeps every segment logged while maintenance is
/// pending table-free.
pub proof fn theorem_deferred_maintenance(c: Config, id: PeerId, log: Seq<Entry>, segs: Seq<Seg<KadNodeP>>, d: Seg<KadNodeP>)
    requires
        group_ok_from::<KadNodeP>(init_node(id), log, c), fully_closed::<KadNodeP>(log),
        chain_holds::<KadNodeP>(replay_from::<KadNodeP>(init_node(id), log), segs, c),
        forall|i: int| 0 <= i < segs.len() ==> free_seg(#[trigger] segs[i]),
        maint_seg(d), seg_holds::<KadNodeP>(chain_state::<KadNodeP>(replay_from::<KadNodeP>(init_node(id), log), segs), d, c),
    ensures
        group_ok_from::<KadNodeP>(init_node(id), log + entries::<KadNodeP>(d) + flat::<KadNodeP>(segs), c),
        fully_closed::<KadNodeP>(log + entries::<KadNodeP>(d) + flat::<KadNodeP>(segs)),
        replay_from::<KadNodeP>(init_node(id), log + entries::<KadNodeP>(d) + flat::<KadNodeP>(segs))
            == seg_state::<KadNodeP>(chain_state::<KadNodeP>(replay_from::<KadNodeP>(init_node(id), log), segs), d),
        seg_holds::<KadNodeP>(replay_from::<KadNodeP>(init_node(id), log), d, c),
{
    assert forall|i: int| 0 <= i < segs.len() implies commute::<KadNodeP>(d, #[trigger] segs[i], c) by { lemma_maint_commutes(c, d, segs[i]); }
    assert(seg_wf::<KadNodeP>(d));
    lemma_defer::<KadNodeP>(init_node(id), log, segs, d, c);
}

} // verus!
