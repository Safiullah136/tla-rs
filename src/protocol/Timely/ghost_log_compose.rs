//! [R5b, R7 2026-10-16] Timely's composition as an instance of the library's, with environment events
//! (`crate::protocol::ghost_log_compose::ComposeProtocolEnv`, `theorem_compose_env`); protocol-side
//! since R7, as Raft's `ghost_log_compose.rs` and Kademlia's `compose.rs` are.
//!
//! The distributed state is the nested Combined model's configuration (`CConfig`); a worker's component
//! is its view (`temp`, `prop`). A segment of a worker's log (one `LAction`) moves the configuration as
//! the model's action does, read off the segment's label and the worker's view after it (`apply_action`);
//! an environment mark (`LMark::RecvCap`, `LMark::Deliver`) moves it as the model's `RecvCap` / `Deliver`
//! do. The premises a step needs of the state (`admits`, `eadmits`) are the environment premises over a
//! state: a `PerformOp` has a legal decomposition (G5), a receive takes the head of its FIFO queue (G2),
//! an accepted frontier and a delivered record meet the parent's premises (G16), a consumed capability is
//! in the pool. The library's fold gives the behavior (`theorem_compose_env`), the model's safety theorem
//! applies (`theorem_compose_safety_t`), and the output theorem (`theorem_frontier_output_t`) says what a
//! worker's log told its operators is never undercut. The receiver's `init` flag is not a premise: it
//! follows from the certificates (`lemma_causal_of_t`), given that each log's first segment is
//! `initialize`'s Propagate (G15).

use vstd::prelude::*;
use crate::protocol::Timely::worker::{LView, LAction, local_step, init_pconfig};
use crate::protocol::Timely::ghost_log::{TimelyP, LMark, LConsts, Entry};
use crate::protocol::Timely::propagate::{frontier_mset, lemma_zcount_frontier_mset};
use crate::protocol::Timely::graph::is_path_sum;
use crate::protocol::Timely::exchange::lemma_zcount_restrict;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::{ComposeProtocol, ComposeProtocolEnv, count, lemma_count_scheduled, lemma_count_nonneg};
use crate::protocol::ghost_log_core::{is_close, close_label, boundaries};
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::combined::{CConfig, cm_all, cri_po, propagate_all as spec_propagate_all, c_next_sendupd, c_next_propagate};
use crate::protocol::Timely::combined_ext::*;
use crate::protocol::Timely::exchange::{EConfig, timestamps, restrict, records, next_performop, next_sendupd, next_recvupd, next_recvcap, gii_at};
use crate::protocol::Timely::exchange_ext::{Ext, inner_part, pos_below, next_performop_ext, next_recvupd_ext, next_recvcap_ext, next_deliver, next_accept, init_config_ext};
use crate::protocol::Timely::order::{PO, justified, minting_self, minting_at};
use crate::protocol::Timely::graph::Dataflow;
use crate::protocol::Timely::propagate::PConfig;

verus! {

/// The decomposition of a `PerformOp` the operator contract supplies (G5): the capabilities
/// dropped, those minted into data messages (with their receivers), those minted for the worker.
#[verifier::reject_recursive_types(T)]
pub struct Decomp<T> {
    pub neg: ZMset<(int, T)>,
    pub mint_msg: ZMset<(int, (int, T))>,
    pub mint_self: ZMset<(int, T)>,
}

/// A worker's view at the start: nothing to send, the records `m` applied to the empty
/// configuration (what `Subgraph::initialize`'s injection of the initial capabilities gives).
pub open spec fn init_view<T, S>(g: Dataflow<T, S>, m: ZMset<(int, T)>) -> LView<T> {
    LView { temp: ZMset::empty(), prop: cm_all(g, init_pconfig(g), m) }
}

/// `restrict` to its own support is the identity on a canonical multiset.
pub proof fn lemma_restrict_support<T>(m: ZMset<T>)
    requires m.wf(),
    ensures restrict(m, m.support()) == m,
{
    let r = restrict(m, m.support());
    lemma_from_counts_wf(m.support(), |t: T| if m.support().contains(t) { m.zcount(t) } else { 0 });
    assert forall|t: T| #[trigger] r.zcount(t) == m.zcount(t) by { lemma_zcount_restrict(m, m.support(), t); }
    lemma_ext(r, m);
}

/// `justified` of nothing.
pub proof fn lemma_justified_empty<T>(po: PO<T>, caps: ZMset<T>)
    ensures justified(po, caps, ZMset::<T>::empty()),
{
    assert forall|t: T| #[trigger] ZMset::<T>::empty().zcount(t) > 0 implies false by { lemma_zcount_empty::<T>(t); }
}

/// The composition's configuration: the dataflow, the scope's external pointstamps, the worker count and
/// the initial capabilities (G15: every worker injects their sum).
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct TCfg<T, S> {
    pub g: Dataflow<T, S>,
    pub e: Ext<(int, T)>,
    pub n: int,
    pub caps0: Seq<ZMset<(int, T)>>,
}

pub open spec fn records0_c<T, S>(cfg: TCfg<T, S>) -> ZMset<(int, T)> {
    sum_range(|q: int| cfg.caps0[q], cfg.n)
}

pub open spec fn init_c<T, S>(cfg: TCfg<T, S>) -> LView<T> {
    init_view(cfg.g, records0_c(cfg))
}

// -------------------------------------------------------------------------------------------
// The premises, over a state
// -------------------------------------------------------------------------------------------

/// G5 at a state: the decomposition `d` of a `PerformOp` with change `delta` by worker `p` is legal
/// against the capabilities `p` holds (`compose::legal_performop`, over `ds` instead of a position).
pub open spec fn legal_decomp<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, p: int, delta: ZMset<(int, T)>, d: Decomp<T>) -> bool {
    let po = cri_po(cfg.g);
    let caps = ds.exch.caps[p];
    &&& d.neg.nonneg() && d.mint_msg.nonneg() && d.mint_self.nonneg()
    &&& forall|x: (int, (int, T))| #[trigger] d.mint_msg.zcount(x) > 0 ==> 0 <= x.0 < cfg.n
    &&& forall|t: (int, T)| #[trigger] d.neg.zcount(t) <= caps.zcount(t)
    &&& minting_self(po, caps, d.mint_self)
    &&& forall|x: (int, (int, T))| #[trigger] d.mint_msg.zcount(x) > 0 ==> minting_at(po, caps, x.1)
    &&& delta == timestamps(d.mint_msg, cfg.n).add(d.mint_self).sub(d.neg)
    &&& forall|t: (int, T)| #[trigger] d.mint_self.zcount(t) != 0 ==> !cfg.e.is_src(t)
    &&& forall|x: (int, (int, T))| #[trigger] d.mint_msg.zcount(x) != 0 ==> !cfg.e.is_src(x.1)
    &&& forall|t: (int, T)| #[trigger] d.neg.zcount(t) != 0 ==> !cfg.e.is_tgt(t)
}

/// The decomposition the step takes (one legal decomposition; the operator contract supplies it).
pub open spec fn decomp_of<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, p: int, delta: ZMset<(int, T)>) -> Decomp<T> {
    choose|d: Decomp<T>| legal_decomp(cfg, ds, p, delta, d)
}

/// G16 at a state: the parent's frontier change `d` accepted by `q` (`compose::accept_ok`).
pub open spec fn accept_ok_c<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, q: int, d: ZMset<(int, T)>) -> bool {
    let po = cri_po(cfg.g);
    let x0 = ds.exch;
    let v = x0.glob[q];
    &&& forall|x: (int, T)| #[trigger] d.zcount(x) != 0 ==> cfg.e.is_src(x)
    &&& forall|x: (int, T)| #[trigger] d.zcount(x) > 0 ==> pos_below(po, v, x)
    &&& forall|x: (int, T)| #[trigger] d.zcount(x) != 0 ==> v.zcount(x) + d.zcount(x) >= 0
    &&& forall|t: (int, T)| #[trigger] cfg.e.is_src(t) && records(x0).zcount(t) - gii_at(x0, q).zcount(t) > 0 ==> pos_below(po, v.add(d), t)
}

/// G16 at a state: the parent's record `x` delivered to `p` (`compose::deliver_ok`).
pub open spec fn deliver_ok_c<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, p: int, x: (int, T)) -> bool {
    &&& 0 <= p < cfg.n
    &&& cfg.e.is_src(x)
    &&& forall|q: int| 0 <= q < cfg.n ==> pos_below(cri_po(cfg.g), #[trigger] ds.exch.glob[q], x)
}

// -------------------------------------------------------------------------------------------
// The steps
// -------------------------------------------------------------------------------------------

/// Worker `i` performs action `a`, its view after it being `v1`: the configuration as the model moves it.
pub open spec fn apply_action<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, a: LAction<T>, v1: LView<T>) -> CConfig<T> {
    let x = ds.exch;
    match a {
        LAction::PerformOp { child, delta } => {
            let d = decomp_of(cfg, ds, i, delta);
            CConfig {
                exch: EConfig {
                    temp: x.temp.update(i, v1.temp),
                    caps: x.caps.update(i, x.caps[i].add(d.mint_self).sub(d.neg)),
                    data_msg: x.data_msg.add(d.mint_msg),
                    ..x
                },
                ..ds
            }
        }
        LAction::SendUpd { msg } => CConfig {
            exch: EConfig {
                temp: x.temp.update(i, v1.temp),
                msg: x.msg.update(i, Seq::new(cfg.n as nat, |q: int| x.msg[i][q].push(msg))),
                ..x
            },
            ..ds
        },
        LAction::RecvUpd { from, seq, msg } => CConfig {
            exch: EConfig {
                msg: x.msg.update(from, x.msg[from].update(i, x.msg[from][i].drop_first())),
                glob: x.glob.update(i, x.glob[i].add(inner_part(cfg.e, msg))),
                ..x
            },
            prop: ds.prop.update(i, v1.prop),
            ..ds
        },
        LAction::Propagate => CConfig { prop: ds.prop.update(i, v1.prop), init: ds.init.update(i, true), ..ds },
        LAction::Accept { d } => CConfig {
            exch: EConfig { glob: x.glob.update(i, x.glob[i].add(d)), ..x },
            prop: ds.prop.update(i, v1.prop),
            ..ds
        },
    }
}

/// What a step needs of the state (the environment premises, and the FIFO head for a receive).
pub open spec fn action_admits<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, a: LAction<T>) -> bool {
    match a {
        LAction::PerformOp { child, delta } => exists|d: Decomp<T>| legal_decomp(cfg, ds, i, delta, d),
        LAction::SendUpd { msg } => true,
        LAction::RecvUpd { from, seq, msg } =>
            0 <= from < cfg.n && ds.init[i] && ds.exch.msg[from][i].len() > 0 && ds.exch.msg[from][i][0] == msg,
        LAction::Propagate => true,
        LAction::Accept { d } => accept_ok_c(cfg, ds, i, d),
    }
}

/// The shape facts the fold keeps, and the buffers canonical.
pub open spec fn dinv_c<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>) -> bool {
    &&& ds.exch.n == cfg.n
    &&& ds.exch.temp.len() == cfg.n && ds.exch.msg.len() == cfg.n && ds.exch.glob.len() == cfg.n && ds.exch.caps.len() == cfg.n
    &&& forall|p: int| 0 <= p < cfg.n ==> #[trigger] ds.exch.msg[p].len() == cfg.n
    &&& ds.prop.len() == cfg.n && ds.init.len() == cfg.n
    &&& forall|p: int| 0 <= p < cfg.n ==> (#[trigger] ds.exch.temp[p]).wf()
}

pub open spec fn dinit_c<T, S>(cfg: TCfg<T, S>) -> CConfig<T> {
    let n = cfg.n;
    CConfig {
        exch: EConfig {
            n,
            temp: Seq::new(n as nat, |p: int| ZMset::<(int, T)>::empty()),
            msg: Seq::new(n as nat, |p: int| Seq::new(n as nat, |q: int| Seq::<ZMset<(int, T)>>::empty())),
            glob: Seq::new(n as nat, |p: int| records0_c(cfg)),
            caps: cfg.caps0,
            data_msg: ZMset::<(int, (int, T))>::empty(),
        },
        prop: Seq::new(n as nat, |p: int| init_c(cfg).prop),
        init: Seq::new(n as nat, |p: int| false),
    }
}

impl<T, S> ComposeProtocol for TimelyP<T, S> {
    type Cfg = TCfg<T, S>;
    type DState = CConfig<T>;

    open spec fn n(cfg: TCfg<T, S>) -> int { cfg.n }
    open spec fn cfg_ok(cfg: TCfg<T, S>) -> bool {
        &&& cfg.n > 0
        &&& cfg.caps0.len() == cfg.n
        &&& cfg.g.wf() && cfg.g.no_zero_cycle()
        &&& cfg.e.wf(cri_po(cfg.g))
        &&& forall|p: int| 0 <= p < cfg.n ==> (#[trigger] cfg.caps0[p]).nonneg()
        &&& forall|p: int, t: (int, T)| 0 <= p < cfg.n && cfg.e.is_ext(t) ==> #[trigger] cfg.caps0[p].zcount(t) == 0
    }
    open spec fn consts(cfg: TCfg<T, S>, i: int) -> LConsts<T, S> { LConsts { g: cfg.g, e: cfg.e } }
    open spec fn init_of(cfg: TCfg<T, S>, i: int) -> LView<T> { init_c(cfg) }
    open spec fn node_of(ds: CConfig<T>, i: int) -> LView<T> { LView { temp: ds.exch.temp[i], prop: ds.prop[i] } }
    open spec fn dinit(cfg: TCfg<T, S>) -> CConfig<T> { dinit_c(cfg) }
    open spec fn dstep(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, log: Seq<Entry<T, S>>, k: int) -> CConfig<T> {
        apply_action(cfg, ds, i, gc::seg_label::<TimelyP<T, S>>(log, k), gc::seg_post_from::<TimelyP<T, S>>(init_c(cfg), log, k))
    }
    open spec fn dnext(cfg: TCfg<T, S>, ds: CConfig<T>, ds_: CConfig<T>) -> bool { c_next_ext(cfg.g, cfg.e, ds, ds_) }
    open spec fn dinv(cfg: TCfg<T, S>, ds: CConfig<T>) -> bool { dinv_c(cfg, ds) }
    open spec fn admits(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, log: Seq<Entry<T, S>>, k: int) -> bool {
        action_admits(cfg, ds, i, gc::seg_label::<TimelyP<T, S>>(log, k))
    }

    proof fn lemma_init(cfg: TCfg<T, S>) {
        let ds = dinit_c(cfg);
        assert forall|p: int| 0 <= p < cfg.n implies (#[trigger] ds.exch.temp[p]).wf() by { lemma_empty_wf::<(int, T)>(); }
        assert forall|i: int| 0 <= i < cfg.n implies #[trigger] Self::node_of(ds, i) == init_c(cfg) by {}
    }

    proof fn lemma_step(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, log: Seq<Entry<T, S>>, k: int) {
        let c = LConsts { g: cfg.g, e: cfg.e };
        let s0 = init_c(cfg);
        gc::lemma_seg_facts::<TimelyP<T, S>>(s0, log, c, k);
        let a = gc::seg_label::<TimelyP<T, S>>(log, k);
        let v0 = gc::seg_pre_from::<TimelyP<T, S>>(s0, log, k);
        let v1 = gc::seg_post_from::<TimelyP<T, S>>(s0, log, k);
        assert(local_step(cfg.g, cfg.e, v0, a, v1));
        assert(v0 == Self::node_of(ds, i));
        lemma_apply_action(cfg, ds, i, a, v0, v1);
    }
}

/// The step of each action is the model's, keeps the shape and moves only worker `i`'s component.
proof fn lemma_apply_action<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, a: LAction<T>, v0: LView<T>, v1: LView<T>)
    requires
        <TimelyP<T, S> as ComposeProtocol>::cfg_ok(cfg), dinv_c(cfg, ds), 0 <= i < cfg.n,
        v0 == (LView { temp: ds.exch.temp[i], prop: ds.prop[i] }),
        local_step(cfg.g, cfg.e, v0, a, v1),
        action_admits(cfg, ds, i, a),
    ensures
        dinv_c(cfg, apply_action(cfg, ds, i, a, v1)),
        c_next_ext(cfg.g, cfg.e, ds, apply_action(cfg, ds, i, a, v1)),
        apply_action(cfg, ds, i, a, v1).exch.temp[i] == v1.temp,
        apply_action(cfg, ds, i, a, v1).prop[i] == v1.prop,
        forall|j: int| 0 <= j < cfg.n && j != i ==>
            #[trigger] apply_action(cfg, ds, i, a, v1).exch.temp[j] == ds.exch.temp[j] && apply_action(cfg, ds, i, a, v1).prop[j] == ds.prop[j],
{
    let g = cfg.g;
    let e = cfg.e;
    let po = cri_po(g);
    let x0 = ds.exch;
    let ds_ = apply_action(cfg, ds, i, a, v1);
    let x1 = ds_.exch;
    match a {
        LAction::PerformOp { child, delta } => {
            let d = decomp_of(cfg, ds, i, delta);
            assert(legal_decomp(cfg, ds, i, delta, d));
            let t0 = x0.temp[i];
            let ts = timestamps(d.mint_msg, cfg.n);
            assert(v1.temp == t0.add(delta));
            lemma_add_assoc(t0, ts.add(d.mint_self), d.neg.neg());
            lemma_add_assoc(t0, ts, d.mint_self);
            assert(t0.add(delta) == t0.add(ts).add(d.mint_self).sub(d.neg));
            assert(x1 == (EConfig {
                caps: x0.caps.update(i, x0.caps[i].add(d.mint_self).sub(d.neg)),
                data_msg: x0.data_msg.add(d.mint_msg),
                temp: x0.temp.update(i, x0.temp[i].add(ts).add(d.mint_self).sub(d.neg)),
                ..x0
            }));
            assert(next_performop(po, x0, x1, i, d.neg, d.mint_msg, d.mint_self));
            assert(next_performop_ext(po, e, x0, x1, i, d.neg, d.mint_msg, d.mint_self));
            assert(c_next_performop_ext(g, e, ds, ds_, i, d.neg, d.mint_msg, d.mint_self));
            lemma_add_wf(t0, delta);
        }
        LAction::SendUpd { msg } => {
            let t0 = x0.temp[i];
            assert(msg == t0);
            let tt = t0.support();
            lemma_restrict_support(t0);
            assert(restrict(t0, tt) == t0);
            lemma_sub_self(t0);
            assert(v1.temp == ZMset::<(int, T)>::empty());
            lemma_justified_empty(po, x0.caps[i]);
            assert(x1 == (EConfig {
                msg: x0.msg.update(i, Seq::new(x0.n as nat, |q: int| x0.msg[i][q].push(restrict(t0, tt)))),
                temp: x0.temp.update(i, x0.temp[i].sub(restrict(t0, tt))),
                ..x0
            }));
            assert(next_sendupd(po, x0, x1, i, tt));
            assert(c_next_sendupd(g, ds, ds_, i, tt));
            lemma_empty_wf::<(int, T)>();
            assert forall|p: int| 0 <= p < cfg.n implies #[trigger] x1.msg[p].len() == cfg.n by {}
        }
        LAction::RecvUpd { from, seq, msg } => {
            assert(x0.msg[from][i][0] == msg);
            assert(x1 == (EConfig {
                msg: x0.msg.update(from, x0.msg[from].update(i, x0.msg[from][i].drop_first())),
                glob: x0.glob.update(i, x0.glob[i].add(inner_part(e, x0.msg[from][i][0]))),
                ..x0
            }));
            assert(next_recvupd_ext(e, x0, x1, from, i));
            assert(v1.prop == cm_all(g, v0.prop, inner_part(e, msg)));
            assert(ds_.prop == ds.prop.update(i, cm_all(g, ds.prop[i], inner_part(e, x0.msg[from][i][0]))));
            assert(c_next_recvupd_ext(g, e, ds, ds_, from, i));
            assert forall|p: int| 0 <= p < cfg.n implies #[trigger] x1.msg[p].len() == cfg.n by {}
        }
        LAction::Propagate => {
            assert(spec_propagate_all(g, v0.prop, v1.prop));
            assert(c_next_propagate(g, ds, ds_, i));
        }
        LAction::Accept { d } => {
            assert(accept_ok_c(cfg, ds, i, d));
            assert(x1 == (EConfig { glob: x0.glob.update(i, x0.glob[i].add(d)), ..x0 }));
            assert(next_accept(po, e, x0, x1, i, d));
            assert(v1.prop == cm_all(g, v0.prop, d));
            assert(c_next_accept(g, e, ds, ds_, i, d));
        }
    }
}

impl<T, S> ComposeProtocolEnv for TimelyP<T, S> {
    open spec fn is_env(m: LMark<T>) -> bool { m is RecvCap || m is Deliver }
    open spec fn estep(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, m: LMark<T>) -> CConfig<T> {
        let x = ds.exch;
        match m {
            LMark::RecvCap { x: cap } => CConfig {
                exch: EConfig {
                    caps: x.caps.update(i, x.caps[i].add(ZMset::<(int, T)>::single(cap, 1))),
                    data_msg: x.data_msg.sub(ZMset::<(int, (int, T))>::single((i, cap), 1)),
                    ..x
                },
                ..ds
            },
            LMark::Deliver { x: rec } => CConfig {
                exch: EConfig { data_msg: x.data_msg.add(ZMset::<(int, (int, T))>::single((i, rec), 1)), ..x },
                ..ds
            },
            _ => ds,
        }
    }
    open spec fn eadmits(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, m: LMark<T>) -> bool {
        match m {
            LMark::RecvCap { x: cap } => 0 <= i < cfg.n && ds.exch.data_msg.zcount((i, cap)) > 0 && !cfg.e.is_tgt(cap),
            LMark::Deliver { x: rec } => deliver_ok_c(cfg, ds, i, rec),
            _ => false,
        }
    }
    proof fn lemma_estep(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, m: LMark<T>) {
        let g = cfg.g;
        let e = cfg.e;
        let x0 = ds.exch;
        let ds_ = Self::estep(cfg, ds, i, m);
        match m {
            LMark::RecvCap { x: cap } => {
                assert(next_recvcap(x0, ds_.exch, i, cap));
                assert(next_recvcap_ext(e, x0, ds_.exch, i, cap));
                assert(c_next_recvcap_ext(g, e, ds, ds_, i, cap));
            }
            LMark::Deliver { x: rec } => {
                assert(next_deliver(cri_po(g), e, x0, ds_.exch, i, rec));
                assert(c_next_deliver(g, e, ds, ds_, i, rec));
            }
            _ => {}
        }
    }
}

// -------------------------------------------------------------------------------------------
// The theorems
// -------------------------------------------------------------------------------------------

/// The fold's initial state is the model's initial configuration (`compose::lemma_init`, over `dinit_c`).
proof fn lemma_dinit_init<T, S>(cfg: TCfg<T, S>)
    requires <TimelyP<T, S> as ComposeProtocol>::cfg_ok(cfg),
    ensures c_init_ext(cfg.g, cfg.e, dinit_c(cfg)),
{
    let g = cfg.g;
    let cc = dinit_c(cfg);
    let x0 = cc.exch;
    let m = records0_c(cfg);
    assert(x0.shape_ok());
    assert forall|p: int| 0 <= p < cfg.n implies #[trigger] cc.prop[p].shape_ok(g) by {}
    assert(cc.shape_ok(g));
    assert forall|p: int, t: (int, T)| 0 <= p < cfg.n implies #[trigger] x0.temp[p].zcount(t) == 0 by { lemma_zcount_empty::<(int, T)>(t); }
    assert forall|p: int, q: int| 0 <= p < cfg.n && 0 <= q < cfg.n implies #[trigger] x0.msg[p][q].len() == 0 by {}
    assert forall|p: int, t: (int, T)| 0 <= p < cfg.n implies #[trigger] x0.caps[p].zcount(t) >= 0 by {}
    assert forall|p: int, t: (int, T)| 0 <= p < cfg.n && cfg.e.is_ext(t) implies #[trigger] x0.caps[p].zcount(t) == 0 by {}
    // records(x0) == records0_c: the pool is empty
    assert forall|t: (int, T)| #[trigger] records(x0).zcount(t) == m.zcount(t) by {
        crate::protocol::Timely::exchange::lemma_zcount_records(x0, t);
        lemma_timestamps_empty_c::<T>(x0.n, t);
        let f0 = |q: int| cfg.caps0[q];
        lemma_zcount_sum_range(f0, cfg.n, t);
        let f1 = crate::protocol::Timely::exchange::caps_counts(x0, t);
        let f2 = |i: int| f0(i).zcount(t);
        assert forall|p: int| 0 <= p < cfg.n implies #[trigger] f1(p) == f2(p) by {}
        lemma_sum_int_congr(f1, f2, cfg.n);
    }
    assert forall|t: (int, T)| cfg.e.is_ext(t) implies #[trigger] m.zcount(t) == 0 by {
        let f0 = |q: int| cfg.caps0[q];
        lemma_zcount_sum_range(f0, cfg.n, t);
        let f2 = |i: int| f0(i).zcount(t);
        let z = |i: int| 0int;
        assert forall|i: int| 0 <= i < cfg.n implies #[trigger] f2(i) == z(i) by {}
        lemma_sum_int_congr(f2, z, cfg.n);
        lemma_sum_int_zero(cfg.n);
    }
    assert forall|p: int, t: (int, T)| 0 <= p < cfg.n && cfg.e.is_inner(t) implies #[trigger] x0.glob[p].zcount(t) == records(x0).zcount(t) by {}
    assert forall|p: int, t: (int, T)| 0 <= p < cfg.n && cfg.e.is_src(t) implies #[trigger] x0.glob[p].zcount(t) >= 0 by {}
    assert forall|p: int, t: (int, T)| 0 <= p < cfg.n && cfg.e.is_tgt(t) implies #[trigger] x0.glob[p].zcount(t) == 0 by {}
    assert forall|x: (int, (int, T))| #[trigger] x0.data_msg.zcount(x) == 0 by { lemma_zcount_empty::<(int, (int, T))>(x); }
    assert(init_config_ext(cfg.e, x0));
    // each worker's propagation starts fresh with the records applied (as compose::lemma_init)
    assert forall|p: int| 0 <= p < cfg.n implies crate::protocol::Timely::propagate::init_config(g, #[trigger] cc.prop[p]) by {
        let pc = cc.prop[p];
        assert(pc == cm_all(g, crate::ports::timely::alpha::init_pconfig(g), m));
        assert forall|l: int, t: T| 0 <= l < pc.nl implies #[trigger] pc.imp[l].zcount(t) == 0 by { lemma_zcount_empty::<T>(t); }
        assert forall|l: int, t: T| 0 <= l < pc.nl implies #[trigger] pc.work[l].zcount(t) == crate::protocol::Timely::propagate::frontier_mset(g.po, pc.pts[l]).zcount(t) by {
            let pts1 = ZMset::<T>::empty().add(crate::protocol::Timely::combined::msg_at(m, l));
            assert(pc.pts[l] == pts1);
            assert(pc.work[l] == ZMset::<T>::empty().add(crate::protocol::Timely::propagate::frontier_changes(g.po, pts1, ZMset::<T>::empty())));
            lemma_zcount_add(ZMset::<T>::empty(), crate::protocol::Timely::propagate::frontier_changes(g.po, pts1, ZMset::<T>::empty()), t);
            lemma_zcount_empty::<T>(t);
            lemma_zcount_sub(crate::protocol::Timely::propagate::frontier_mset(g.po, pts1), crate::protocol::Timely::propagate::frontier_mset(g.po, ZMset::<T>::empty()), t);
            crate::protocol::Timely::propagate::lemma_zcount_frontier_mset(g.po, ZMset::<T>::empty(), t);
            lemma_frontier_empty_c::<T>(g.po, t);
        }
    }
    assert forall|p: int, loc: int, t: T| 0 <= p < cfg.n && 0 <= loc < g.nl implies
        #[trigger] cc.prop[p].pts[loc].zcount(t) == x0.glob[p].zcount((loc, t)) by {
        let pc = cc.prop[p];
        assert(pc.pts[loc] == ZMset::<T>::empty().add(crate::protocol::Timely::combined::msg_at(m, loc)));
        lemma_zcount_add(ZMset::<T>::empty(), crate::protocol::Timely::combined::msg_at(m, loc), t);
        lemma_zcount_empty::<T>(t);
        crate::protocol::Timely::exchange::lemma_zcount_slice(m, loc, t);
    }
}

/// The pool's pointstamps, with the pool empty, are none.
proof fn lemma_timestamps_empty_c<T>(n: int, t: (int, T))
    ensures timestamps(ZMset::<(int, (int, T))>::empty(), n).zcount(t) == 0,
{
    crate::protocol::Timely::exchange::lemma_zcount_timestamps(ZMset::<(int, (int, T))>::empty(), n, t);
    let h = crate::protocol::Timely::exchange::pool_counts(ZMset::<(int, (int, T))>::empty(), t);
    let z = |i: int| 0int;
    assert forall|p: int| 0 <= p < n implies #[trigger] h(p) == z(p) by { lemma_zcount_empty::<(int, (int, T))>((p, t)); }
    lemma_sum_int_congr(h, z, n);
    lemma_sum_int_zero(n);
}

/// The frontier of the empty multiset is empty.
proof fn lemma_frontier_empty_c<T>(po: PO<T>, t: T)
    ensures !crate::protocol::Timely::order::frontier(po, ZMset::<T>::empty()).contains(t),
{
    assert(ZMset::<T>::empty().support() =~= Set::<T>::empty());
}

/// THE COMPOSITION THEOREM, in the library's shape: N worker logs certified from the initial view (G15),
/// with their environment marks at closed points, interleaved by any schedule of their events the
/// environment admits (G2's FIFO heads, G5's decompositions, G16's parent premises, the pool), form a
/// behavior of the nested Combined model.
pub proof fn theorem_compose_timely<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>)
    requires
        gc::certs_ok_env::<TimelyP<T, S>>(cfg, logs),
        gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, sched),
        gc::causal_env::<TimelyP<T, S>>(cfg, logs, sched),
    ensures c_behavior_ext(cfg.g, cfg.e, gc::behavior_of_env::<TimelyP<T, S>>(cfg, logs, sched)),
{
    gc::theorem_compose_env::<TimelyP<T, S>>(cfg, logs, sched);
    lemma_dinit_init(cfg);
    let b = gc::behavior_of_env::<TimelyP<T, S>>(cfg, logs, sched);
    assert(b[0] == dinit_c(cfg));
    assert forall|i: int| 0 <= i < b.len() - 1 implies c_next_ext(cfg.g, cfg.e, #[trigger] b[i], b[i + 1]) by {}
}

/// Frontier safety after every event of such a schedule (`safe_combined_ext`).
pub proof fn theorem_compose_safety_timely<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, k: int)
    requires
        gc::certs_ok_env::<TimelyP<T, S>>(cfg, logs),
        gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, sched),
        gc::causal_env::<TimelyP<T, S>>(cfg, logs, sched),
        0 <= k <= sched.len(),
    ensures safe_combined_ext(cfg.g, cfg.e, gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k)),
{
    theorem_compose_timely(cfg, logs, sched);
    let b = gc::behavior_of_env::<TimelyP<T, S>>(cfg, logs, sched);
    theorem_combined_safe_ext(cfg.g, cfg.e, b, k);
    assert(b[k] == gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k));
}

// -------------------------------------------------------------------------------------------
// The receiver is initialized: a fact of the certificates, not a premise
// -------------------------------------------------------------------------------------------

/// Event `c` of a log closes a Propagate.
pub open spec fn is_propagate_event<T, S>(log: Seq<Entry<T, S>>, c: int) -> bool {
    gc::ev_is_close::<TimelyP<T, S>>(log, c) && gc::seg_label::<TimelyP<T, S>>(log, gc::segno::<TimelyP<T, S>>(log, c)) == LAction::<T>::Propagate
}

/// The step premises without the receiver's flag: what the environment is asked (G2, G5, G16, the
/// pool); the flag follows from the certificates (`lemma_causal_of_t`).
pub open spec fn action_admits_t<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, a: LAction<T>) -> bool {
    match a {
        LAction::RecvUpd { from, seq, msg } => 0 <= from < cfg.n && ds.exch.msg[from][i].len() > 0 && ds.exch.msg[from][i][0] == msg,
        _ => action_admits(cfg, ds, i, a),
    }
}

pub open spec fn admits_t<T, S>(cfg: TCfg<T, S>, ds: CConfig<T>, i: int, log: Seq<Entry<T, S>>, k: int) -> bool {
    if gc::ev_is_close::<TimelyP<T, S>>(log, k) {
        action_admits_t(cfg, ds, i, gc::seg_label::<TimelyP<T, S>>(log, gc::segno::<TimelyP<T, S>>(log, k)))
    } else {
        <TimelyP<T, S> as ComposeProtocolEnv>::eadmits(cfg, ds, i, gc::ev_mark::<TimelyP<T, S>>(log, k))
    }
}

/// The environment assumption Timely's theorem takes: `causal_env` less the receiver's flag.
pub open spec fn causal_t<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        admits_t(cfg, gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k))
}

/// Worker `i`'s flag after `k` events is set iff one of its Propagate events ran among them.
proof fn lemma_init_flag<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, k: int, i: int)
    requires 0 <= k <= sched.len(), 0 <= i < cfg.n,
    ensures
        gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k).init.len() == cfg.n,
        gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k).init[i]
            == exists|j: int| 0 <= j < k && #[trigger] sched[j] == i && is_propagate_event(logs[i], count(sched, i, j)),
    decreases k,
{
    if k == 0 {
        assert(!gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, 0).init[i]);
    } else {
        lemma_init_flag(cfg, logs, sched, k - 1, i);
        let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k - 1);
        let ds_ = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k);
        let n = sched[k - 1];
        let c = count(sched, n, k - 1);
        let log = logs[n];
        let fired = n == i && is_propagate_event(log, c);
        // the flag after: set by the Propagate of `n`, untouched by everything else
        if gc::ev_is_close::<TimelyP<T, S>>(log, c) {
            match gc::seg_label::<TimelyP<T, S>>(log, gc::segno::<TimelyP<T, S>>(log, c)) {
                LAction::Propagate => { assert(ds_.init == ds.init.update(n, true)); }
                _ => { assert(ds_.init == ds.init); }
            }
        } else {
            assert(ds_.init == ds.init);
        }
        assert(ds_.init.len() == cfg.n);
        if fired {
            assert(ds_.init[i]);
            assert(sched[k - 1] == i && is_propagate_event(logs[i], count(sched, i, k - 1)));
        } else {
            assert(ds_.init[i] == ds.init[i]);
            if exists|j: int| 0 <= j < k && #[trigger] sched[j] == i && is_propagate_event(logs[i], count(sched, i, j)) {
                let j = choose|j: int| 0 <= j < k && #[trigger] sched[j] == i && is_propagate_event(logs[i], count(sched, i, j));
                assert(j < k - 1);
            }
        }
    }
}

/// Boundaries increase with the index.
proof fn lemma_boundaries_mono<T, S>(log: Seq<Entry<T, S>>, a: int, b: int)
    requires 0 <= a < b < boundaries::<TimelyP<T, S>>(log).len(),
    ensures boundaries::<TimelyP<T, S>>(log)[a] < boundaries::<TimelyP<T, S>>(log)[b],
    decreases b - a,
{
    gc::lemma_boundaries_adjacent::<TimelyP<T, S>>(log, b - 1);
    if a < b - 1 { lemma_boundaries_mono::<T, S>(log, a, b - 1); }
}

/// The first Close of a log with a segment is an event closing segment 0.
proof fn lemma_first_close_event<T, S>(log: Seq<Entry<T, S>>)
    requires gc::nsegs::<TimelyP<T, S>>(log) >= 1,
    ensures exists|c0: int| 0 <= c0 < gc::nevents::<TimelyP<T, S>>(log) && #[trigger] gc::ev_pos::<TimelyP<T, S>>(log, c0) == gc::seg_hi::<TimelyP<T, S>>(log, 0) - 1
        && gc::ev_is_close::<TimelyP<T, S>>(log, c0) && gc::segno::<TimelyP<T, S>>(log, c0) == 0,
{
    gc::lemma_boundaries_adjacent::<TimelyP<T, S>>(log, 0);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TimelyP<T, S>>(log);
    let f = gc::seg_hi::<TimelyP<T, S>>(log, 0) - 1;
    assert(is_close(log[f]));
    assert(gc::is_event::<TimelyP<T, S>>(log[f]));
    gc::lemma_events_basic::<TimelyP<T, S>>(log);
    let c0 = choose|c0: int| 0 <= c0 < gc::nevents::<TimelyP<T, S>>(log) && #[trigger] gc::ev_pos::<TimelyP<T, S>>(log, c0) == f;
    assert(forall|t: int| 0 <= t < f ==> !is_close(#[trigger] log[t]));
    gc::lemma_boundaries_no_close::<TimelyP<T, S>>(log, f);
    assert(gc::segno::<TimelyP<T, S>>(log, c0) == 0);
}

/// In a log whose first segment is a Propagate, every RecvUpd event comes after a Propagate event.
proof fn lemma_recv_after_propagate<T, S>(log: Seq<Entry<T, S>>, c: int)
    requires
        gc::nsegs::<TimelyP<T, S>>(log) >= 1, gc::seg_label::<TimelyP<T, S>>(log, 0) == LAction::<T>::Propagate,
        0 <= c < gc::nevents::<TimelyP<T, S>>(log), gc::ev_is_close::<TimelyP<T, S>>(log, c),
        gc::seg_label::<TimelyP<T, S>>(log, gc::segno::<TimelyP<T, S>>(log, c)) is RecvUpd,
    ensures exists|c0: int| 0 <= c0 < c && is_propagate_event(log, c0),
{
    gc::lemma_close_event_segment::<TimelyP<T, S>>(log, c);
    let p = gc::ev_pos::<TimelyP<T, S>>(log, c);
    let j = gc::segno::<TimelyP<T, S>>(log, c);
    assert(j >= 1);
    lemma_first_close_event::<T, S>(log);
    let c0 = choose|c0: int| 0 <= c0 < gc::nevents::<TimelyP<T, S>>(log) && #[trigger] gc::ev_pos::<TimelyP<T, S>>(log, c0) == gc::seg_hi::<TimelyP<T, S>>(log, 0) - 1
        && gc::ev_is_close::<TimelyP<T, S>>(log, c0) && gc::segno::<TimelyP<T, S>>(log, c0) == 0;
    assert(is_propagate_event(log, c0));
    // segment j ends after segment 0: the Propagate's Close lies before p
    lemma_boundaries_mono::<T, S>(log, 1, j + 1);
    assert(gc::ev_pos::<TimelyP<T, S>>(log, c0) < p);
    if c0 > c { gc::lemma_events_increasing::<TimelyP<T, S>>(log, c, c0); }
    assert(c0 < c);
}

/// The receiver's flag is set at every receive the schedule runs: the certificates' first action is a
/// Propagate, and a worker's events run in their order.
pub proof fn lemma_causal_of_t<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>)
    requires
        gc::certs_ok_env::<TimelyP<T, S>>(cfg, logs),
        forall|i: int| 0 <= i < cfg.n ==> gc::nsegs::<TimelyP<T, S>>(#[trigger] logs[i]) >= 1 && gc::seg_label::<TimelyP<T, S>>(logs[i], 0) == LAction::<T>::Propagate,
        gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, sched),
        causal_t(cfg, logs, sched),
    ensures gc::causal_env::<TimelyP<T, S>>(cfg, logs, sched),
{
    assert forall|k: int| 0 <= k < sched.len() implies
        gc::admits_env::<TimelyP<T, S>>(cfg, gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k)) by {
        let i = sched[k];
        let c = count(sched, i, k);
        let log = logs[i];
        let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k);
        assert(admits_t(cfg, ds, i, log, c));
        if gc::ev_is_close::<TimelyP<T, S>>(log, c) {
            let a = gc::seg_label::<TimelyP<T, S>>(log, gc::segno::<TimelyP<T, S>>(log, c));
            if let LAction::RecvUpd { from, seq, msg } = a {
                lemma_count_nonneg(sched, i, k);
                lemma_recv_after_propagate(log, c);
                let c0 = choose|c0: int| 0 <= c0 < c && is_propagate_event(log, c0);
                lemma_count_scheduled(sched, i, k, c0);
                let j = choose|j: int| 0 <= j < k && #[trigger] sched[j] == i && count(sched, i, j) == c0;
                lemma_init_flag(cfg, logs, sched, k, i);
                assert(ds.init[i]);
            }
        }
    }
}

/// THE COMPOSITION THEOREM with the environment asked only what it owes (G2, G5, G16, the pool).
pub proof fn theorem_compose_timely_t<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>)
    requires
        gc::certs_ok_env::<TimelyP<T, S>>(cfg, logs),
        forall|i: int| 0 <= i < cfg.n ==> gc::nsegs::<TimelyP<T, S>>(#[trigger] logs[i]) >= 1 && gc::seg_label::<TimelyP<T, S>>(logs[i], 0) == LAction::<T>::Propagate,
        gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, sched),
        causal_t(cfg, logs, sched),
    ensures c_behavior_ext(cfg.g, cfg.e, gc::behavior_of_env::<TimelyP<T, S>>(cfg, logs, sched)),
{
    lemma_causal_of_t(cfg, logs, sched);
    theorem_compose_timely(cfg, logs, sched);
}

// -------------------------------------------------------------------------------------------
// Safety and the output theorem, over what the environment owes
// -------------------------------------------------------------------------------------------

/// Frontier safety after every event of such a schedule (`safe_combined_ext`), under `causal_t`.
pub proof fn theorem_compose_safety_t<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, k: int)
    requires
        gc::certs_ok_env::<TimelyP<T, S>>(cfg, logs),
        forall|i: int| 0 <= i < cfg.n ==> gc::nsegs::<TimelyP<T, S>>(#[trigger] logs[i]) >= 1 && gc::seg_label::<TimelyP<T, S>>(logs[i], 0) == LAction::<T>::Propagate,
        gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, sched),
        causal_t(cfg, logs, sched),
        0 <= k <= sched.len(),
    ensures safe_combined_ext(cfg.g, cfg.e, gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k)),
{
    lemma_causal_of_t(cfg, logs, sched);
    theorem_compose_safety_timely(cfg, logs, sched, k);
}

/// THE OUTPUT THEOREM (roadmap §2.4), over the library's fold: after any event, the frontier a worker
/// `p` that has completed a Propagate has told its operators at an input `loc2` (`Subgraph::lemma_frontier_told`:
/// the frontier of its view's implications there, as a 0/1 multiset) has an element at or below where
/// any pointstamp in the system (a record `(loc1, t)` not at a scope output) could result in along any
/// path summary `s` to `loc2`: no operator is told a frontier the system's pointstamps could still undercut.
pub proof fn theorem_frontier_output_t<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, k: int, p: int, loc1: int, t: T, loc2: int, s: S)
    requires
        gc::certs_ok_env::<TimelyP<T, S>>(cfg, logs),
        forall|i: int| 0 <= i < cfg.n ==> gc::nsegs::<TimelyP<T, S>>(#[trigger] logs[i]) >= 1 && gc::seg_label::<TimelyP<T, S>>(logs[i], 0) == LAction::<T>::Propagate,
        gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, sched),
        causal_t(cfg, logs, sched),
        0 <= k <= sched.len(), 0 <= p < cfg.n,
        exists|j: int| 0 <= j < k && #[trigger] sched[j] == p && is_propagate_event(logs[p], count(sched, p, j)),
        records(gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k).exch).zcount((loc1, t)) > 0, !cfg.e.is_tgt((loc1, t)),
        is_path_sum(cfg.g, loc1, loc2, s),
    ensures
        exists|t2: T| #[trigger] frontier_mset(cfg.g.po, <TimelyP<T, S> as ComposeProtocol>::node_of(gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k), p).prop.imp[loc2]).zcount(t2) > 0
            && cfg.g.po.le(t2, cfg.g.results_in(t, s)),
{
    theorem_compose_safety_t(cfg, logs, sched, k);
    let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k);
    lemma_causal_of_t(cfg, logs, sched);
    gc::lemma_ds_at_props_env::<TimelyP<T, S>>(cfg, logs, sched, k); // the fold's shape: `ds.exch.n == cfg.n`
    assert(ds.exch.n == cfg.n);
    lemma_init_flag(cfg, logs, sched, k, p);
    assert(ds.init[p]);
    assert(records(ds.exch).zcount((loc1, t)) > 0 && is_path_sum(cfg.g, loc1, loc2, s) && ds.init[p]);
    assert(exists|t2: T| #[trigger] crate::protocol::Timely::order::frontier(cfg.g.po, ds.prop[p].imp[loc2]).contains(t2) && cfg.g.po.le(t2, cfg.g.results_in(t, s)));
    let t2 = choose|t2: T| #[trigger] crate::protocol::Timely::order::frontier(cfg.g.po, ds.prop[p].imp[loc2]).contains(t2) && cfg.g.po.le(t2, cfg.g.results_in(t, s));
    lemma_zcount_frontier_mset(cfg.g.po, ds.prop[p].imp[loc2], t2);
    assert(<TimelyP<T, S> as ComposeProtocol>::node_of(ds, p).prop == ds.prop[p]);
    assert(frontier_mset(cfg.g.po, <TimelyP<T, S> as ComposeProtocol>::node_of(ds, p).prop.imp[loc2]).zcount(t2) > 0 && cfg.g.po.le(t2, cfg.g.results_in(t, s)));
}

} // verus!
