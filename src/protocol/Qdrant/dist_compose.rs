//! [QD9-1, QD9-5] The apply layer on the shared composition (docs/ghost-log/qdrant/roadmap.md §10): every action
//! of a node keeps the distributed invariant (`dist::dinv_s`), so the certified logs of the committed log and the
//! peers, interleaved by a schedule under which every entry applied had been served, form a behavior of the
//! distributed model (`ghost_log_compose`, `ghost_log_run`). Safety is read off the invariant: agreement (P3) and
//! the responses (P4's distributed part).
use vstd::prelude::*;
use super::dist::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry};
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run::RunProtocol;

verus! {

// ---------------------------------------------------------------
// Frames
// ---------------------------------------------------------------

/// A step that sends nothing leaves the network as it was.
proof fn lemma_no_sends<M: Machine>(net: Set<AMsg<M>>)
    ensures net.union(Seq::<AMsg<M>>::empty().to_set()) == net,
{
    assert(Seq::<AMsg<M>>::empty().to_set() =~= Set::<AMsg<M>>::empty());
    assert(net.union(Set::<AMsg<M>>::empty()) =~= net);
}

/// A step that sends one message adds it.
proof fn lemma_one_send<M: Machine>(net: Set<AMsg<M>>, m: AMsg<M>)
    ensures net.union(seq![m].to_set()) == net.insert(m),
{
    assert(seq![m].to_set() =~= set![m]) by {
        assert forall|x: AMsg<M>| #[trigger] seq![m].to_set().contains(x) <==> set![m].contains(x) by {
            if seq![m].contains(x) { let k = choose|k: int| 0 <= k < seq![m].len() && seq![m][k] == x; }
            if x == m { assert(seq![m][0] == m); }
        }
    }
    assert(net.union(set![m]) =~= net.insert(m));
}

/// The run over one more operation.
pub proof fn lemma_run_push<M: Machine>(c: M::C, s: M::S, ops: Seq<M::O>, o: M::O)
    ensures run::<M>(c, s, ops.push(o)) == M::next(c, run::<M>(c, s, ops), o),
{
    assert(ops.push(o).drop_last() =~= ops);
}

/// A prefix of a sequence extended is a prefix of the extension.
proof fn lemma_prefix_push<T>(a: Seq<T>, b: Seq<T>, x: T)
    requires a.is_prefix_of(b),
    ensures a.is_prefix_of(b.push(x)),
{
    assert forall|k: int| 0 <= k < a.len() implies a[k] == #[trigger] b.push(x)[k] by { assert(a[k] == b[k]); }
}

// ---------------------------------------------------------------
// Every action keeps the invariant
// ---------------------------------------------------------------

/// THE STEP: an action of node `i` (an `Apply` consuming an entry in the network) keeps the distributed invariant
/// and is a step of the distributed model.
pub proof fn lemma_dstep<M: Machine>(cfg: ACfg<M>, ds: AState<M>, i: int, post: ANode<M>, label: ALabel<M>, sent: Seq<AMsg<M>>)
    requires
        dinv_s(cfg, ds), 0 <= i < nn(cfg),
        node_step::<M>(consts_of(cfg, i), ds.nodes[i], post, label, sent),
        label matches ALabel::Apply { me, idx, o, r } ==> ds.net.contains(AMsg::<M>::Entry { to: me, idx, o }),
    ensures
        dinv_s(cfg, dstep_s(cfg, ds, i, post, sent)),
        dnext_s(cfg, ds, dstep_s(cfg, ds, i, post, sent)),
{
    let ds2 = dstep_s(cfg, ds, i, post, sent);
    assert(ds2.nodes[i] == post);
    assert(node_step::<M>(consts_of(cfg, i), ds.nodes[i], ds2.nodes[i], label, sent));
    match label {
        ALabel::Commit { o } => {
            lemma_no_sends(ds.net);
            assert forall|j: int| 1 <= j < nn(cfg) implies #[trigger] peer_ok(cfg, ds2, j) by {
                assert(peer_ok(cfg, ds, j));
                lemma_prefix_push(ds.nodes[j].ops, committed(ds), o);
            }
            assert forall|m: AMsg<M>| #[trigger] ds2.net.contains(m) implies msg_ok(cfg, ds2, m) by {
                assert(msg_ok(cfg, ds, m));
            }
        },
        ALabel::Serve { to, idx } => {
            let m0 = AMsg::<M>::Entry { to, idx, o: ds.nodes[0].ops[idx] };
            lemma_one_send(ds.net, m0);
            assert(ds2.nodes =~= ds.nodes);
            assert forall|j: int| 1 <= j < nn(cfg) implies #[trigger] peer_ok(cfg, ds2, j) by {
                assert(peer_ok(cfg, ds, j));
            }
            assert forall|m: AMsg<M>| #[trigger] ds2.net.contains(m) implies msg_ok(cfg, ds2, m) by {
                if m != m0 { assert(msg_ok(cfg, ds, m)); }
            }
        },
        ALabel::Apply { me, idx, o, r } => {
            let m0 = AMsg::<M>::Reply { from: i, idx, o, r };
            lemma_one_send(ds.net, m0);
            // the entry consumed is the committed operation at the peer's next index
            assert(msg_ok(cfg, ds, AMsg::<M>::Entry { to: me, idx, o }));
            assert(peer_ok(cfg, ds, i));
            let a = ds.nodes[i].ops;
            assert(a.push(o).is_prefix_of(committed(ds))) by {
                assert forall|k: int| 0 <= k < a.push(o).len() implies a.push(o)[k] == #[trigger] committed(ds)[k] by {
                    if k < a.len() { assert(a[k] == committed(ds)[k]); }
                }
            }
            lemma_run_push::<M>(cfg.c, cfg.s0, a, o);
            assert forall|j: int| 1 <= j < nn(cfg) implies #[trigger] peer_ok(cfg, ds2, j) by {
                if j != i { assert(peer_ok(cfg, ds, j)); }
            }
            assert forall|m: AMsg<M>| #[trigger] ds2.net.contains(m) implies msg_ok(cfg, ds2, m) by {
                if m != m0 {
                    assert(msg_ok(cfg, ds, m));
                    match m {
                        AMsg::Reply { from, idx: k, o: o2, r: r2 } => {
                            if from == i { assert(a.push(o)[k] == a[k]); }
                        },
                        _ => {},
                    }
                }
            }
        },
    }
}

// ---------------------------------------------------------------
// The library's composition and run theorem
// ---------------------------------------------------------------

pub open spec fn dinit_s<M: Machine>(cfg: ACfg<M>) -> AState<M> {
    AState { nodes: Seq::new(nn(cfg) as nat, |i: int| init_node(cfg)), net: Set::empty() }
}

/// The message a segment consumes: its trigger's.
pub open spec fn trig_msg<M: Machine>(e: Option<Entry<Apply<M>>>) -> Option<AMsg<M>> {
    match e {
        Some(Entry::Recv(_, m)) => Some(m),
        _ => None,
    }
}

impl<M: Machine> ComposeProtocol for Apply<M> {
    type Cfg = ACfg<M>;
    type DState = AState<M>;

    open spec fn n(cfg: ACfg<M>) -> int { nn(cfg) }
    open spec fn cfg_ok(cfg: ACfg<M>) -> bool { true }
    open spec fn consts(cfg: ACfg<M>, i: int) -> AConsts<M> { consts_of(cfg, i) }
    open spec fn init_of(cfg: ACfg<M>, i: int) -> ANode<M> { init_node(cfg) }
    open spec fn node_of(ds: AState<M>, i: int) -> ANode<M> { ds.nodes[i] }
    open spec fn dinit(cfg: ACfg<M>) -> AState<M> { dinit_s(cfg) }
    open spec fn dstep(cfg: ACfg<M>, ds: AState<M>, i: int, log: Seq<Entry<Self>>, k: int) -> AState<M> {
        dstep_s(cfg, ds, i, gc::seg_post_from::<Apply<M>>(init_node(cfg), log, k), gc::seg_sent::<Apply<M>>(log, k))
    }
    open spec fn dnext(cfg: ACfg<M>, ds: AState<M>, ds_: AState<M>) -> bool { dnext_s(cfg, ds, ds_) }
    open spec fn dinv(cfg: ACfg<M>, ds: AState<M>) -> bool { dinv_s(cfg, ds) }
    /// What the network guarantees before the segment runs: the entry it consumes was served.
    open spec fn admits(cfg: ACfg<M>, ds: AState<M>, i: int, log: Seq<Entry<Self>>, k: int) -> bool {
        trig_msg::<M>(gc::seg_trig::<Apply<M>>(log, k)) matches Some(m) ==> ds.net.contains(m)
    }

    proof fn lemma_init(cfg: ACfg<M>) {
        let ds = dinit_s(cfg);
        assert forall|i: int| 1 <= i < nn(cfg) implies #[trigger] peer_ok(cfg, ds, i) by {
            assert(ds.nodes[i].ops.is_prefix_of(committed(ds)));
        }
    }

    proof fn lemma_step(cfg: ACfg<M>, ds: AState<M>, i: int, log: Seq<Entry<Self>>, k: int) {
        gc::lemma_seg_facts::<Apply<M>>(init_node(cfg), log, consts_of(cfg, i), k);
        let label = gc::seg_label::<Apply<M>>(log, k);
        let post = gc::seg_post_from::<Apply<M>>(init_node(cfg), log, k);
        let sent = gc::seg_sent::<Apply<M>>(log, k);
        lemma_dstep(cfg, ds, i, post, label, sent);
    }
}

impl<M: Machine> RunProtocol for Apply<M> {
    type Pkt = AMsg<M>;

    open spec fn consumed(cfg: ACfg<M>, i: int, log: Seq<Entry<Self>>, k: int) -> Option<AMsg<M>> {
        trig_msg::<M>(gc::seg_trig::<Apply<M>>(log, k))
    }
    open spec fn emits(cfg: ACfg<M>, j: int, log: Seq<Entry<Self>>, k: int, p: AMsg<M>) -> bool {
        gc::seg_sent::<Apply<M>>(log, k).contains(p)
    }
    open spec fn in_net(cfg: ACfg<M>, ds: AState<M>, p: AMsg<M>) -> bool { ds.net.contains(p) }
    open spec fn node_scope(cfg: ACfg<M>, i: int, log: Seq<Entry<Self>>) -> bool { true }

    proof fn lemma_emits_in_net(cfg: ACfg<M>, ds: AState<M>, j: int, log: Seq<Entry<Self>>, k: int, p: AMsg<M>) {
        assert(gc::seg_sent::<Apply<M>>(log, k).to_set().contains(p));
    }

    proof fn lemma_in_net_kept(cfg: ACfg<M>, ds: AState<M>, j: int, log: Seq<Entry<Self>>, k: int, p: AMsg<M>) {
    }

    proof fn lemma_admits(cfg: ACfg<M>, ds: AState<M>, i: int, log: Seq<Entry<Self>>, k: int) {
    }
}

// ---------------------------------------------------------------
// Safety
// ---------------------------------------------------------------

/// THE SAFETY THEOREM OF THE APPLY LAYER: in every state that satisfies the distributed invariant,
/// - every peer's state is the machine's run over the first operations of the committed sequence, as many as it
///   applied; so two peers that applied the same number of operations hold the same state (P3, agreement);
/// - an answer in the network for the operation at an index names the committed operation there, and its sender
///   had applied it (P4's distributed part: no client is told before the operation is applied, and none is told
///   of an operation that was not committed at that index).
pub proof fn theorem_apply_safety<M: Machine>(cfg: ACfg<M>, ds: AState<M>)
    requires dinv_s(cfg, ds),
    ensures
        forall|i: int| 1 <= i < nn(cfg) ==> (#[trigger] ds.nodes[i]).ops == committed(ds).take(ds.nodes[i].ops.len() as int)
            && ds.nodes[i].st == run::<M>(cfg.c, cfg.s0, committed(ds).take(ds.nodes[i].ops.len() as int)),
        forall|i: int, j: int| #![trigger ds.nodes[i], ds.nodes[j]] 1 <= i < nn(cfg) && 1 <= j < nn(cfg)
            && ds.nodes[i].ops.len() == ds.nodes[j].ops.len() ==> ds.nodes[i].st == ds.nodes[j].st && ds.nodes[i].ops == ds.nodes[j].ops,
        forall|from: int, idx: int, o: M::O, r: M::R| #[trigger] ds.net.contains(AMsg::<M>::Reply { from, idx, o, r }) ==>
            1 <= from < nn(cfg) && 0 <= idx < ds.nodes[from].ops.len() && idx < committed(ds).len() && committed(ds)[idx] == o,
{
    assert forall|i: int| 1 <= i < nn(cfg) implies (#[trigger] ds.nodes[i]).ops == committed(ds).take(ds.nodes[i].ops.len() as int)
        && ds.nodes[i].st == run::<M>(cfg.c, cfg.s0, committed(ds).take(ds.nodes[i].ops.len() as int)) by {
        assert(peer_ok(cfg, ds, i));
        assert(ds.nodes[i].ops =~= committed(ds).take(ds.nodes[i].ops.len() as int));
    }
    assert forall|from: int, idx: int, o: M::O, r: M::R| #[trigger] ds.net.contains(AMsg::<M>::Reply { from, idx, o, r }) implies
        1 <= from < nn(cfg) && 0 <= idx < ds.nodes[from].ops.len() && idx < committed(ds).len() && committed(ds)[idx] == o by {
        assert(msg_ok(cfg, ds, AMsg::<M>::Reply { from, idx, o, r }));
        assert(peer_ok(cfg, ds, from));
        assert(ds.nodes[from].ops[idx] == committed(ds)[idx]);
    }
}

} // verus!
