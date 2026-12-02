//! [T0] The pure-spec composition instance, T0's acceptance (docs/ghost-log/tikv/roadmap.md §5):
//! one store hosting key `a`, the environment node; the TSO issues `Begin 10` then `Begin 20`; the store
//! learns of them in the order 20, 10 (two passive evidence marks) and then runs `Prewrite(10, a)` with
//! the evidence that 10 has begun. The schedule runs the environment's two segments and then the store's.
//! `theorem_t0` composes the three segments into a behaviour of the spec, with the spec's invariant at
//! every state and the lock on `a` held by 10 at the end. No TiKV code is involved: this checks that the
//! out-of-order evidence is scheduled correctly (the environment's own order, not the store's arrival
//! order), that the view re-derives `lower` (`Begin` writes `initial_floor` only), and that the full
//! local certificate of `Prewrite` (guard with evidence, effect, frame) lifts to the spec's `step`.
use vstd::prelude::*;
use super::model::*;
use super::ghost_log::*;
use super::compose::*;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_core::{boundaries, is_close};

verus! {

// ---------------------------------------------------------------------------------------------------
// The configuration and the logs
// ---------------------------------------------------------------------------------------------------

pub open spec fn key_a() -> int { 1 }

pub open spec fn intent(primary: int, floor: int) -> Intent {
    Intent { primary, keys: Set::empty().insert(primary), data_keys: Set::empty().insert(primary), initial_floor: floor, deletes: Set::empty(), lockable: Set::empty().insert(primary) }
}

/// Two transactions, 10 and 20, both on key `a`; one store (index 0) hosts `a`; node 1 is the environment.
pub open spec fn cfg0() -> TCfg {
    TCfg {
        c: Map::empty().insert(10int, intent(key_a(), 11)).insert(20int, intent(key_a(), 21)),
        n: 1,
        home: Map::empty().insert(key_a(), 0int),
        one_pc: Set::empty(), // [1PC-3]
        pessimistic: Set::empty(), // [T4a]
    }
}

pub open spec fn begin(t: int) -> TLabel { TLabel { action: Action::Begin { txn: t }, ev: no_ev() } }

pub open spec fn prewrite(t: int, k: int) -> TLabel {
    TLabel { action: Action::Prewrite { txn: t, key: k }, ev: Ev { begun: true, above_sp: true, ..no_ev() } }
}

/// The environment node's log: `Begin 10`, then `Begin 20`, in the TSO's issue order.
pub open spec fn env_log1() -> Seq<Entry> { action_seg(cfg0(), Seq::empty(), begin(10)) }
pub open spec fn env_log() -> Seq<Entry> { action_seg(cfg0(), env_log1(), begin(20)) }

/// The store's log: the evidence of 20 arrives before the evidence of 10 (passive marks), then the
/// store prewrites `a` for 10.
pub open spec fn store_marks() -> Seq<Entry> {
    Seq::empty().push(crate::protocol::ghost_log_core::mark_entry(TMark::Evidence(Action::Begin { txn: 20 })))
        .push(crate::protocol::ghost_log_core::mark_entry(TMark::Evidence(Action::Begin { txn: 10 })))
}
pub open spec fn store_log() -> Seq<Entry> { action_seg(cfg0(), store_marks(), prewrite(10, key_a())) }

pub open spec fn logs0() -> Seq<Seq<Entry>> { seq![store_log(), env_log()] }

/// The schedule: the environment's two segments, then the store's.
pub open spec fn sched0() -> Seq<int> { seq![1int, 1int, 0int] }

// ---------------------------------------------------------------------------------------------------
// The configuration is well formed
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_cfg0_ok()
    ensures tcfg_ok(cfg0()),
{
    let cfg = cfg0();
    assert forall|t: int| #![auto] cfg.c.dom().contains(t) implies t > 0 && cfg.c[t].keys.contains(cfg.c[t].primary)
        && cfg.c[t].data_keys.subset_of(cfg.c[t].keys) && cfg.c[t].initial_floor > t by {
        assert(t == 10 || t == 20);
    }
    assert forall|t: int, k: int| cfg.c.dom().contains(t) && #[trigger] cfg.c[t].keys.contains(k) implies
        cfg.home.dom().contains(k) && 0 <= cfg.home[k] < cfg.n by {
        assert(k == key_a());
    }
    assert forall|t: int, k: int| cfg.c.dom().contains(t) && #[trigger] cfg.c[t].lockable.contains(k) implies
        cfg.home.dom().contains(k) && 0 <= cfg.home[k] < cfg.n by {
        assert(k == key_a());
    }
}

// ---------------------------------------------------------------------------------------------------
// Segment boundaries of the logs built here
// ---------------------------------------------------------------------------------------------------

proof fn lemma_push_sets_boundaries(log: Seq<Entry>, fs: Seq<(Field, Value)>)
    ensures boundaries::<TikvP>(push_sets(log, fs)) == boundaries::<TikvP>(log),
        push_sets(log, fs).len() == log.len() + fs.len(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_push_sets_boundaries(log, fs.drop_last());
        let l1 = push_sets(log, fs.drop_last());
        let l2 = push_sets(log, fs);
        assert(l2 == l1.push(Entry::Set(fs.last().0, fs.last().1)));
        assert(l2.drop_last() =~= l1);
        assert(!is_close::<TikvP>(l2.last()));
    }
}

/// A segment adds exactly one boundary, at its end.
pub proof fn lemma_action_seg_boundaries(cfg: TCfg, log: Seq<Entry>, label: TLabel)
    ensures ({
        let seg = action_seg(cfg, log, label);
        &&& boundaries::<TikvP>(seg) == boundaries::<TikvP>(log).push(seg.len() as int)
        &&& seg.len() > log.len()
    }),
{
    crate::protocol::TiKV::ghost_log::lemma_opener(cfg, label);
    let l1 = log.push(opener(cfg, label));
    assert(l1.drop_last() =~= log);
    assert(!is_close::<TikvP>(l1.last()));
    assert(boundaries::<TikvP>(l1) == boundaries::<TikvP>(log));
    let fs = local_sets(cfg, replay(log), label);
    lemma_push_sets_boundaries(l1, fs);
    let l2 = push_sets(l1, fs);
    let seg = action_seg(cfg, log, label);
    assert(seg == l2.push(Entry::Close(label)));
    assert(seg.drop_last() =~= l2);
    assert(is_close::<TikvP>(seg.last()));
}

/// A segment keeps the log below it.
pub proof fn lemma_action_seg_prefix(cfg: TCfg, log: Seq<Entry>, label: TLabel)
    ensures forall|k: int| 0 <= k < log.len() ==> #[trigger] action_seg(cfg, log, label)[k] == log[k],
        action_seg(cfg, log, label).last() == Entry::Close(label),
{
    crate::protocol::TiKV::ghost_log::lemma_opener(cfg, label);
    let l1 = log.push(opener(cfg, label));
    let fs = local_sets(cfg, replay(log), label);
    lemma_push_sets_prefix(l1, fs);
    let l2 = push_sets(l1, fs);
    let seg = action_seg(cfg, log, label);
    assert forall|k: int| 0 <= k < log.len() implies #[trigger] seg[k] == log[k] by {
        assert(l1[k] == log[k]);
        assert(l2[k] == l1[k]);
    }
}

proof fn lemma_push_sets_prefix(log: Seq<Entry>, fs: Seq<(Field, Value)>)
    ensures forall|k: int| 0 <= k < log.len() ==> #[trigger] push_sets(log, fs)[k] == log[k],
        push_sets(log, fs).len() == log.len() + fs.len(),
    decreases fs.len(),
{
    if fs.len() > 0 { lemma_push_sets_prefix(log, fs.drop_last()); }
}

proof fn lemma_mark_boundaries(log: Seq<Entry>, m: TMark)
    ensures boundaries::<TikvP>(log.push(crate::protocol::ghost_log_core::mark_entry(m))) == boundaries::<TikvP>(log),
{
    let l1 = log.push(crate::protocol::ghost_log_core::mark_entry(m));
    assert(l1.drop_last() =~= log);
    assert(!is_close::<TikvP>(l1.last()));
}

/// The environment's log has two segments, the second ending at the log's end.
proof fn lemma_env_boundaries()
    ensures
        gc::nsegs::<TikvP>(env_log()) == 2,
        gc::seg_hi::<TikvP>(env_log(), 0) == env_log1().len(),
        gc::seg_hi::<TikvP>(env_log(), 1) == env_log().len(),
{
    let e0 = Seq::<Entry>::empty();
    assert(boundaries::<TikvP>(e0) == seq![0int]);
    lemma_action_seg_boundaries(cfg0(), e0, begin(10));
    lemma_action_seg_boundaries(cfg0(), env_log1(), begin(20));
    let b = boundaries::<TikvP>(env_log());
    assert(b == seq![0int].push(env_log1().len() as int).push(env_log().len() as int));
    assert(b.len() == 3);
    assert(b[1] == env_log1().len() as int);
    assert(b[2] == env_log().len() as int);
}

/// The store's log has one segment, ending at the log's end.
proof fn lemma_store_boundaries()
    ensures
        gc::nsegs::<TikvP>(store_log()) == 1,
        gc::seg_hi::<TikvP>(store_log(), 0) == store_log().len(),
{
    let e0 = Seq::<Entry>::empty();
    assert(boundaries::<TikvP>(e0) == seq![0int]);
    let m1 = e0.push(crate::protocol::ghost_log_core::mark_entry(TMark::Evidence(Action::Begin { txn: 20 })));
    lemma_mark_boundaries(e0, TMark::Evidence(Action::Begin { txn: 20 }));
    lemma_mark_boundaries(m1, TMark::Evidence(Action::Begin { txn: 10 }));
    assert(store_marks() == m1.push(crate::protocol::ghost_log_core::mark_entry(TMark::Evidence(Action::Begin { txn: 10 }))));
    assert(boundaries::<TikvP>(store_marks()) == seq![0int]);
    lemma_action_seg_boundaries(cfg0(), store_marks(), prewrite(10, key_a()));
    let b = boundaries::<TikvP>(store_log());
    assert(b == seq![0int].push(store_log().len() as int));
    assert(b.len() == 2);
    assert(b[1] == store_log().len() as int);
}

// ---------------------------------------------------------------------------------------------------
// The two logs are certificates
// ---------------------------------------------------------------------------------------------------

/// The environment's projection after its two segments.
pub open spec fn env_after() -> Proj {
    local_apply(cfg0(), local_apply(cfg0(), proj_init(), no_ev(), Action::Begin { txn: 10 }), no_ev(), Action::Begin { txn: 20 })
}

proof fn lemma_env_cert()
    ensures
        log_inv(cfg0(), 1, env_log()), fully_closed(env_log()),
        replay(env_log()) == env_after(),
{
    let cfg = cfg0();
    lemma_empty_log(cfg, 1);
    assert(local_guard(cfg, 1, proj_init(), no_ev(), Action::Begin { txn: 10 }));
    lemma_action_seg(cfg, 1, Seq::empty(), begin(10));
    let s1 = local_apply(cfg, proj_init(), no_ev(), Action::Begin { txn: 10 });
    assert(replay(env_log1()) == s1);
    assert(s1.clock == 10);
    assert(local_guard(cfg, 1, s1, no_ev(), Action::Begin { txn: 20 }));
    lemma_action_seg(cfg, 1, env_log1(), begin(20));
}

/// The store's projection after its segment.
pub open spec fn store_after() -> Proj {
    local_apply(cfg0(), proj_init(), Ev { begun: true, above_sp: true, ..no_ev() }, Action::Prewrite { txn: 10, key: key_a() })
}

proof fn lemma_store_cert()
    ensures
        log_inv(cfg0(), 0, store_log()), fully_closed(store_log()),
        replay(store_log()) == store_after(),
{
    let cfg = cfg0();
    lemma_empty_log(cfg, 0);
    let e0 = Seq::<Entry>::empty();
    let m1 = e0.push(crate::protocol::ghost_log_core::mark_entry(TMark::Evidence(Action::Begin { txn: 20 })));
    lemma_mark(cfg, 0, e0, TMark::Evidence(Action::Begin { txn: 20 }));
    lemma_mark(cfg, 0, m1, TMark::Evidence(Action::Begin { txn: 10 }));
    assert(store_marks() == m1.push(crate::protocol::ghost_log_core::mark_entry(TMark::Evidence(Action::Begin { txn: 10 }))));
    assert(replay(store_marks()) == proj_init());
    assert(local_guard(cfg, 0, proj_init(), Ev { begun: true, above_sp: true, ..no_ev() }, Action::Prewrite { txn: 10, key: key_a() }));
    lemma_action_seg(cfg, 0, store_marks(), prewrite(10, key_a()));
}

// ---------------------------------------------------------------------------------------------------
// The library's premises: certificates, the schedule, causality
// ---------------------------------------------------------------------------------------------------

proof fn lemma_certs_ok0()
    ensures gc::certs_ok::<TikvP>(cfg0(), logs0()),
{
    lemma_cfg0_ok();
    lemma_env_cert();
    lemma_store_cert();
    let logs = logs0();
    assert(logs.len() == 2);
    assert(logs[0] == store_log() && logs[1] == env_log());
    assert forall|i: int| 0 <= i < 2 implies gc::node_cert_from::<TikvP>(proj_init(), #[trigger] logs[i], (cfg0(), i)) by {
        if i == 0 { assert(log_inv(cfg0(), 0, store_log())); } else { assert(log_inv(cfg0(), 1, env_log())); }
    }
}

proof fn lemma_counts()
    ensures
        gc::count(sched0(), 1, 0) == 0, gc::count(sched0(), 1, 1) == 1, gc::count(sched0(), 1, 2) == 2,
        gc::count(sched0(), 0, 0) == 0, gc::count(sched0(), 0, 1) == 0, gc::count(sched0(), 0, 2) == 0,
{
    reveal_with_fuel(gc::count, 4);
}

proof fn lemma_sched_ok0()
    ensures gc::sched_ok::<TikvP>(cfg0(), logs0(), sched0()),
{
    lemma_env_boundaries();
    lemma_store_boundaries();
    lemma_counts();
    let sched = sched0();
    let logs = logs0();
    assert forall|k: int| 0 <= k < sched.len() implies
        0 <= #[trigger] sched[k] < 2 && gc::count(sched, sched[k], k) < gc::nsegs::<TikvP>(logs[sched[k]]) by {
        if k == 0 || k == 1 { assert(sched[k] == 1); } else { assert(sched[k] == 0); }
    }
}

/// The composed state after the environment's two segments: the environment holds both floors.
proof fn lemma_ds_at_2()
    ensures ({
        let ds2 = gc::ds_at::<TikvP>(cfg0(), logs0(), sched0(), 2);
        &&& ds2.env == env_after()
        &&& ds2.stores == ds_init(cfg0()).stores
    }),
{
    lemma_env_boundaries();
    lemma_env_cert();
    lemma_counts();
    let cfg = cfg0();
    let logs = logs0();
    let sched = sched0();
    let ds0 = ds_init(cfg);
    let ds1 = gc::ds_at::<TikvP>(cfg, logs, sched, 1);
    let ds2 = gc::ds_at::<TikvP>(cfg, logs, sched, 2);
    reveal_with_fuel(gc::ds_at, 4);
    assert(sched[0] == 1 && sched[1] == 1 && sched[2] == 0);
    assert(logs[1] == env_log() && logs[0] == store_log());
    assert(gc::ds_at::<TikvP>(cfg, logs, sched, 0) == ds0);
    assert(ds1 == TikvP::dstep(cfg, ds0, 1, env_log(), 0));
    assert(ds2 == TikvP::dstep(cfg, ds1, 1, env_log(), 1));
    assert(ds0.stores.len() == 1);
    assert(ds1.stores == ds0.stores);
    assert(ds2.stores == ds0.stores);
    assert(env_log().take(env_log().len() as int) =~= env_log());
    assert(ds2.env == gc::seg_post_from::<TikvP>(proj_init(), env_log(), 1));
    assert(ds2.env == replay(env_log()));
}

proof fn lemma_causal0()
    ensures gc::causal::<TikvP>(cfg0(), logs0(), sched0()),
{
    lemma_env_boundaries();
    lemma_store_boundaries();
    lemma_counts();
    lemma_ds_at_2();
    let cfg = cfg0();
    let logs = logs0();
    let sched = sched0();
    assert forall|k: int| 0 <= k < sched.len() implies
        TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k), #[trigger] sched[k], logs[sched[k]], gc::count(sched, sched[k], k)) by {
        if k == 2 {
            let ds2 = gc::ds_at::<TikvP>(cfg, logs, sched, 2);
            let label = gc::seg_label::<TikvP>(store_log(), 0);
            lemma_action_seg_prefix(cfg, store_marks(), prewrite(10, key_a()));
            assert(store_log()[store_log().len() - 1] == Entry::Close(prewrite(10, key_a())));
            assert(label == prewrite(10, key_a()));
            assert(ds2.env.initial_floor.dom().contains(10));
            assert(global(cfg, ds2).lower.dom().contains(10));
        } else {
            // an environment segment: `Begin` carries no evidence
            let label = gc::seg_label::<TikvP>(env_log(), gc::count(sched, 1, k));
            lemma_action_seg_prefix(cfg, env_log1(), begin(20));
            lemma_action_seg_prefix(cfg, Seq::empty(), begin(10));
            if k == 0 {
                assert(env_log1().len() > 0);
                assert(env_log()[env_log1().len() - 1] == env_log1()[env_log1().len() - 1]);
                assert(env_log1()[env_log1().len() - 1] == Entry::Close(begin(10)));
                assert(label == begin(10));
            } else {
                assert(env_log()[env_log().len() - 1] == Entry::Close(begin(20)));
                assert(label == begin(20));
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The theorem: the instance is a behaviour of the spec, safe at every state, and ends with 10's lock
// ---------------------------------------------------------------------------------------------------

#[verifier::rlimit(30)] // [T4a] `global_chars` gained the pessimistic fields
pub proof fn theorem_t0()
    ensures
        behavior(cfg0().c, spec_states(cfg0(), logs0(), sched0()), spec_actions(cfg0(), logs0(), sched0())),
        forall|k: int| 0 <= k <= 3 ==> inv(cfg0().c, #[trigger] spec_states(cfg0(), logs0(), sched0())[k]),
        spec_states(cfg0(), logs0(), sched0())[3].locks.dom().contains(key_a()),
        spec_states(cfg0(), logs0(), sched0())[3].locks[key_a()] == 10,
        spec_states(cfg0(), logs0(), sched0())[3].lower[10] == 11,
        spec_states(cfg0(), logs0(), sched0())[3].lower[20] == 21,
{
    lemma_certs_ok0();
    lemma_sched_ok0();
    lemma_causal0();
    let cfg = cfg0();
    let logs = logs0();
    let sched = sched0();
    theorem_compose_tikv(cfg, logs, sched);
    gc::theorem_compose::<TikvP>(cfg, logs, sched);
    // the final composed state: the store holds 10's lock on `a`, the environment both floors
    lemma_store_boundaries();
    lemma_store_cert();
    lemma_counts();
    lemma_ds_at_2();
    let ds2 = gc::ds_at::<TikvP>(cfg, logs, sched, 2);
    let ds3 = gc::ds_at::<TikvP>(cfg, logs, sched, 3);
    reveal_with_fuel(gc::ds_at, 4);
    assert(sched[2] == 0 && logs[0] == store_log());
    assert(ds3 == TikvP::dstep(cfg, ds2, 0, store_log(), 0));
    assert(store_log().take(store_log().len() as int) =~= store_log());
    assert(ds3.stores.len() == 1);
    assert(ds3.stores[0] == replay(store_log()));
    assert(ds3.stores[0] == store_after());
    assert(ds3.env == env_after());
    assert(gc::ds_props::<TikvP>(cfg, logs, sched, 3, ds3));
    lemma_global_chars(cfg, ds3);
    let g3 = global(cfg, ds3);
    assert(spec_states(cfg, logs, sched)[3] == g3);
    assert(ds3.stores[0].locks.dom().contains(key_a()) && ds3.stores[0].locks[key_a()] == 10);
    assert(hosted(cfg, key_a()) && home_of(cfg, key_a()) == 0);
    assert(g3.locks.dom().contains(key_a()) && g3.locks[key_a()] == 10);
    assert(!gpushed(cfg, ds3).dom().contains(10) && !gpushed(cfg, ds3).dom().contains(20));
    assert(g3.lower[10] == 11 && g3.lower[20] == 21);
}

} // verus!
