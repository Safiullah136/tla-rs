//! [T-slice] The drivers: the interleavings of roadmap §5 as verified runs of the slice's commands on the store
//! contract (`store.rs`). Each driver takes the verbatim commands' `process_write` through a snapshot, folds the
//! certificate into the history (`segments.rs`) and hands the batch to the store's effect event; the store's
//! invariant holds throughout and the history only grows. (i) another key commits between a command's snapshot
//! and its effect (`drive_commit_commit`); (ii) a read whose snapshot falls between a batch's effect and its
//! receipt (`drive_read_after_effect`); (iv) a duplicate commit completing without a write while another key's
//! command is in flight (`drive_duplicate_in_flight`); and the run of the slice, a prewrite followed by its commit
//! (`drive_prewrite_commit`). (iii), the partially acquired latch, waits for `latch.rs` (T2-fw).

use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, is_encoded};
use crate::ports::tikv::surface::views::{MvccView, lock_at, view_ok};
use crate::ports::tikv::surface::couple::{mine, fresh_at, fresh_start, view_after, untouched, commit_chain, commit_keys_cost, commit_outcome};
use crate::ports::tikv::surface::segments::{keys_hosted, muts_hosted, outside, floor_of, extends, commit_log, prewrite_log,
    lemma_commit_segments, lemma_prewrite_segments, lemma_commit_chain_stable, lemma_commit_chain_untouched,
    lemma_commit_log_extends, lemma_prewrite_log_extends, lemma_extends_trans, lemma_extends_refl, lemma_kid_distinct,
    lemma_muts_optimistic, lemma_muts_hosted_perm, commit_outcome_at};
use crate::ports::tikv::surface::store::{Engine, Receipt, store_inv, read_admitted, read_log, lets_through_unbypassed,
    lemma_read_log_inv, lemma_lets_through_unbypassed};
use crate::ports::tikv::storage::kv::{Snapshot, WriteData, Modify};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use crate::ports::tikv::storage::mvcc::reader::{PointGetterBuilder, pg_gate, read_lock_ok, read_value_ok};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::txn::commands::{Commit, Prewrite, WriteCommand, WriteContext, WriteResult};
use crate::ports::tikv::storage::txn::commands::commit::commit_gate;
use crate::ports::tikv::storage::txn::commands::prewrite::{prewriter_gate, prewriter_cert, prewrite_chain, permuted, muts, Optimistic};
use crate::ports::tikv::storage::txn::Result;
use crate::ports::tikv::storage::lock_manager::LockManager;
use crate::ports::tikv::txn_types::{Key, Mutation, OldValue, TimeStamp, Value};

verus! {

// ---------------------------------------------------------------------------------------------------
// What a request needs of the store it runs on
// ---------------------------------------------------------------------------------------------------

/// A commit request the store can run: its keys hosted here and the transaction's, the two timestamps a TSO pair
/// with room in the byte counter, the commit timestamp fresh at each key (the evidence and the `wf` facts,
/// `coupling.md` §5).
pub open spec fn commit_ready(cfg: TCfg, i: int, log: Seq<Entry>, c: Commit) -> bool {
    &&& keys_hosted(cfg, i, c.keys@, c.lock_ts.0 as int) && tx_known(cfg, c.lock_ts.0 as int)
    &&& c.lock_ts.0 < c.commit_ts.0
    &&& commit_keys_cost(c.keys@) <= usize::MAX
    &&& forall|j: int| 0 <= j < c.keys@.len() ==> fresh_at(replay(log), kid((#[trigger] c.keys@[j]).0@), c.commit_ts.0 as int)
}

/// A prewrite request the store can run: its mutations hosted here with the client contract (`muts_hosted`), the
/// start timestamp fresh at each key.
pub open spec fn prewrite_ready(cfg: TCfg, i: int, log: Seq<Entry>, p: Prewrite) -> bool {
    &&& muts_hosted(cfg, i, p.mutations@, p.start_ts.0 as int) && tx_known(cfg, p.start_ts.0 as int)
    &&& floor_of(p.start_ts, p.min_commit_ts) == cfg.c[p.start_ts.0 as int].initial_floor
    &&& forall|j: int| 0 <= j < p.mutations@.len() ==>
        fresh_start(replay(log), kid((#[trigger] p.mutations@[j]).spec_key().0@), p.start_ts.0 as int)
}

/// Two requests on disjoint keys (what the latches of T2 will give).
pub open spec fn disjoint_keys(a: Seq<Key>, b: Seq<Key>) -> bool {
    forall|j: int, j2: int| 0 <= j < a.len() && 0 <= j2 < b.len() ==> (#[trigger] a[j]).0@ != (#[trigger] b[j2]).0@
}

/// A ready commit passes the command's gate at any well-formed view.
pub proof fn lemma_commit_gate(cfg: TCfg, i: int, log: Seq<Entry>, c: Commit, v: MvccView)
    requires commit_ready(cfg, i, log, c), view_ok(v),
    ensures commit_gate(c.keys@, v),
{
}

/// The keys of two disjoint requests have distinct ids: the other request's keys are `outside` this one's.
pub proof fn lemma_disjoint_outside(cfg: TCfg, i: int, a: Seq<Key>, b: Seq<Key>, ta: int, tb: int)
    requires keys_hosted(cfg, i, a, ta), keys_hosted(cfg, i, b, tb), disjoint_keys(a, b),
    ensures forall|j: int| 0 <= j < a.len() ==> outside(b, kid((#[trigger] a[j]).0@)),
{
    assert forall|j: int| 0 <= j < a.len() implies outside(b, kid((#[trigger] a[j]).0@)) by {
        assert forall|j2: int| 0 <= j2 < b.len() implies kid(#[trigger] b[j2].0@) != kid(a[j].0@) by {
            lemma_kid_distinct(b[j2].0@, a[j].0@);
        }
    }
}

/// A commit whose keys are all unlocked at the view writes nothing: every outcome is the duplicate's.
pub proof fn lemma_commit_chain_unlocked(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int)
    requires
        commit_chain(v, keys, start_ts, cts, states, outs),
        forall|j2: int| 0 <= j2 < keys.len() ==> lock_at(v, (#[trigger] keys[j2]).0@) is None,
        0 <= j <= keys.len(),
    ensures states[j] == states[0],
    decreases j,
{
    if j > 0 {
        lemma_commit_chain_unlocked(v, keys, start_ts, cts, states, outs, j - 1);
        assert(commit_outcome_at(v, keys, start_ts, cts, states, outs, j - 1));
        assert(outs[j - 1] is None);
    }
}

// ---------------------------------------------------------------------------------------------------
// (i) another key commits between a command's snapshot and its effect
// ---------------------------------------------------------------------------------------------------

/// `a` and `b` commit disjoint keys; `a` takes its snapshot first, `b` runs to its effect, then `a` takes effect:
/// `a`'s certificate, made at the earlier snapshot, is re-read at the later history (certificate stability).
pub fn drive_commit_commit<E: Engine, L: LockManager>(e: &mut E, a: Commit, b: Commit, ca: WriteContext<'_, L>, cb: WriteContext<'_, L>)
    -> (r: Result<()>)
    requires
        store_inv(old(e).cfg(), old(e).id(), old(e).log(), old(e).view()),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), a),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b),
        disjoint_keys(a.keys@, b.keys@),
    ensures
        store_inv(e.cfg(), e.id(), e.log(), e.view()),
        e.cfg() == old(e).cfg(), e.id() == old(e).id(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost ag = a;
    let ghost bg = b;
    let ghost ak = a.keys@;
    let ghost bk = b.keys@;
    proof {
        lemma_commit_gate(cfg, i, h0, a, v0);
        lemma_commit_gate(cfg, i, h0, b, v0);
        lemma_extends_refl(h0);
    }
    // a's snapshot, then b's: b runs to its effect first
    let snap_a = e.snapshot();
    let snap_b = e.snapshot();
    let ghost sa = snap_a;
    let ghost sb = snap_b;
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log1 = commit_log(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    proof {
        lemma_commit_segments(cfg, i, h0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        assert(sB.last() == sB[nb]);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let _receipt_b = e.write(batch_b, Ghost(log1));
    let ghost v1 = e.view();
    let ghost delta = sB[nb].modifies@;
    // a's effect: its chain, certified at v0, holds at v1 (b's batch does not concern a's keys)
    let ra = <Commit as WriteCommand<E::Snap, L>>::process_write(a, snap_a, ca);
    let ghost rag = ra;
    let wa = match ra { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sA, oA) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, ak, ag.lock_ts, ag.commit_ts, states, outs) && wa.to_be_write.modifies@ == states.last().modifies@;
    let ghost na = ak.len() as int;
    let ghost log2 = commit_log(cfg, log1, ak, ag.lock_ts.0 as int, ag.commit_ts.0 as int, oA, na);
    proof {
        assert forall|j: int| 0 <= j < ak.len() implies untouched(delta, (#[trigger] ak[j]).0@) by {
            lemma_commit_chain_untouched(v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, ak[j].0@, nb);
        }
        lemma_commit_chain_stable(v0, delta, ak, ag.lock_ts, ag.commit_ts, sA, oA);
        assert(v1 == view_after(v0, delta));
        lemma_disjoint_outside(cfg, i, ak, bk, ag.lock_ts.0 as int, bg.lock_ts.0 as int);
        assert forall|j: int| 0 <= j < ak.len() implies fresh_at(replay(log1), kid((#[trigger] ak[j]).0@), ag.commit_ts.0 as int) by {
            assert(outside(bk, kid(ak[j].0@)));
            assert(fresh_at(replay(h0), kid(ak[j].0@), ag.commit_ts.0 as int));
        }
        lemma_commit_segments(cfg, i, log1, v1, ak, ag.lock_ts, ag.commit_ts, sA, oA, na);
        lemma_commit_log_extends(cfg, log1, ak, ag.lock_ts.0 as int, ag.commit_ts.0 as int, oA, na);
        lemma_extends_trans(h0, log1, log2);
        assert(sA.last() == sA[na]);
    }
    let WriteResult { to_be_write: batch_a, .. } = wa;
    let _receipt_a = e.write(batch_a, Ghost(log2));
    Ok(())
}

// ---------------------------------------------------------------------------------------------------
// (ii) a read whose snapshot falls between a batch's effect and its receipt
// ---------------------------------------------------------------------------------------------------

/// `b` commits and takes effect; before its receipt a point read of `key` at `ts` takes its snapshot and reads; then
/// the receipt. The value read is the one the read's certified segment names (`read_value_ok` at the store's view).
pub fn drive_read_after_effect<E: Engine, L: LockManager>(e: &mut E, b: Commit, cb: WriteContext<'_, L>, key: Key, ts: TimeStamp)
    -> (r: Result<Option<Value>>)
    requires
        store_inv(old(e).cfg(), old(e).id(), old(e).log(), old(e).view()),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b),
        is_encoded(key.0@), mine(old(e).cfg(), old(e).id(), kid(key.0@)), ts.0 < u64::MAX,
    ensures
        store_inv(e.cfg(), e.id(), e.log(), e.view()),
        e.cfg() == old(e).cfg(), e.id() == old(e).id(), extends(old(e).log(), e.log()),
        r is Ok ==> read_admitted(e.view(), key, ts) && read_value_ok(e.view(), key.0@, ts.0 as int, false, r.unwrap()),
{
    let ghost cfg = e.cfg();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost bg = b;
    let ghost bk = b.keys@;
    proof {
        lemma_commit_gate(cfg, i, h0, b, v0);
        lemma_extends_refl(h0);
    }
    let snap_b = e.snapshot();
    let ghost sb = snap_b;
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log1 = commit_log(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    proof {
        lemma_commit_segments(cfg, i, h0, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, h0, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        assert(sB.last() == sB[nb]);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let receipt_b = e.write(batch_b, Ghost(log1));
    let ghost v1 = e.view();
    // the read's snapshot, between the effect and the receipt
    let rs = e.read_snapshot(&key, ts);
    let ghost log_r = e.log();
    let builder = PointGetterBuilder::new(rs, ts);
    let ghost bypass = builder.bypass_locks;
    proof {
        lemma_read_log_inv(cfg, i, log1, v1, key, ts, bypass);
        lemma_extends_trans(h0, log1, log_r);
    }
    let mut getter = builder.build()?;
    let val = getter.get(&key)?;
    e.applied(receipt_b);
    proof {
        if lock_at(v1, key.0@) is Some {
            lemma_lets_through_unbypassed(lock_at(v1, key.0@).unwrap(), key, ts, getter.bypass_locks);
        }
        assert(read_admitted(v1, key, ts));
    }
    Ok(val)
}

// ---------------------------------------------------------------------------------------------------
// (iv) a duplicate commit completes without a write while another key's command is in flight
// ---------------------------------------------------------------------------------------------------

/// `b` takes its snapshot; `d`, whose keys are all unlocked (its records installed already), runs and completes
/// without a write; then `b` takes effect.
pub fn drive_duplicate_in_flight<E: Engine, L: LockManager>(e: &mut E, d: Commit, b: Commit, cd: WriteContext<'_, L>, cb: WriteContext<'_, L>)
    -> (r: Result<()>)
    requires
        store_inv(old(e).cfg(), old(e).id(), old(e).log(), old(e).view()),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), d),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), b),
        disjoint_keys(d.keys@, b.keys@),
        forall|j: int| 0 <= j < d.keys@.len() ==> lock_at(old(e).view(), (#[trigger] d.keys@[j]).0@) is None,
    ensures
        store_inv(e.cfg(), e.id(), e.log(), e.view()),
        e.cfg() == old(e).cfg(), e.id() == old(e).id(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost dg = d;
    let ghost bg = b;
    let ghost dk = d.keys@;
    let ghost bk = b.keys@;
    proof {
        lemma_commit_gate(cfg, i, h0, d, v0);
        lemma_commit_gate(cfg, i, h0, b, v0);
        lemma_extends_refl(h0);
    }
    let snap_b = e.snapshot();
    let snap_d = e.snapshot();
    let ghost sd = snap_d;
    let rd = <Commit as WriteCommand<E::Snap, L>>::process_write(d, snap_d, cd);
    let ghost rdg = rd;
    let wd = match rd { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sD, oD) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, dk, dg.lock_ts, dg.commit_ts, states, outs) && wd.to_be_write.modifies@ == states.last().modifies@;
    let ghost nd = dk.len() as int;
    let ghost log1 = commit_log(cfg, h0, dk, dg.lock_ts.0 as int, dg.commit_ts.0 as int, oD, nd);
    proof {
        lemma_commit_segments(cfg, i, h0, v0, dk, dg.lock_ts, dg.commit_ts, sD, oD, nd);
        lemma_commit_log_extends(cfg, h0, dk, dg.lock_ts.0 as int, dg.commit_ts.0 as int, oD, nd);
        lemma_commit_chain_unlocked(v0, dk, dg.lock_ts, dg.commit_ts, sD, oD, nd);
        assert(sD[nd].modifies@.len() == 0);
        assert(view_after(v0, sD[nd].modifies@) == v0);
    }
    // nothing to write: the completion appends the (empty) segments alone
    e.complete(Ghost(log1));
    // b takes effect: its chain was certified at v0, which is still the view
    let ghost sb = snap_b;
    let rb = <Commit as WriteCommand<E::Snap, L>>::process_write(b, snap_b, cb);
    let ghost rbg = rb;
    let wb = match rb { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sB, oB) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v0, bk, bg.lock_ts, bg.commit_ts, states, outs) && wb.to_be_write.modifies@ == states.last().modifies@;
    let ghost nb = bk.len() as int;
    let ghost log2 = commit_log(cfg, log1, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
    proof {
        lemma_disjoint_outside(cfg, i, bk, dk, bg.lock_ts.0 as int, dg.lock_ts.0 as int);
        assert forall|j: int| 0 <= j < bk.len() implies fresh_at(replay(log1), kid((#[trigger] bk[j]).0@), bg.commit_ts.0 as int) by {
            assert(outside(dk, kid(bk[j].0@)));
            assert(fresh_at(replay(h0), kid(bk[j].0@), bg.commit_ts.0 as int));
        }
        lemma_commit_segments(cfg, i, log1, v0, bk, bg.lock_ts, bg.commit_ts, sB, oB, nb);
        lemma_commit_log_extends(cfg, log1, bk, bg.lock_ts.0 as int, bg.commit_ts.0 as int, oB, nb);
        lemma_extends_trans(h0, log1, log2);
        assert(sB.last() == sB[nb]);
    }
    let WriteResult { to_be_write: batch_b, .. } = wb;
    let _receipt_b = e.write(batch_b, Ghost(log2));
    Ok(())
}

// ---------------------------------------------------------------------------------------------------
// The run of the slice: a prewrite, then its commit
// ---------------------------------------------------------------------------------------------------

/// Transaction `t` prewrites its mutations and takes effect, then commits the same keys and takes effect.
pub fn drive_prewrite_commit<E: Engine, L: LockManager>(e: &mut E, p: Prewrite, c: Commit, cp: WriteContext<'_, L>, cc: WriteContext<'_, L>)
    -> (r: Result<()>)
    requires
        store_inv(old(e).cfg(), old(e).id(), old(e).log(), old(e).view()),
        prewriter_gate(p.spec_prewriter(arbitrary()), old(e).view(), cp.facts()),
        prewrite_ready(old(e).cfg(), old(e).id(), old(e).log(), p),
        commit_ready(old(e).cfg(), old(e).id(), old(e).log(), c),
    ensures
        store_inv(e.cfg(), e.id(), e.log(), e.view()),
        e.cfg() == old(e).cfg(), e.id() == old(e).id(), extends(old(e).log(), e.log()),
{
    let ghost cfg = e.cfg();
    let ghost i = e.id();
    let ghost h0 = e.log();
    let ghost v0 = e.view();
    let ghost pg = p;
    let ghost pp = p.spec_prewriter(arbitrary());
    let ghost cg = c;
    let ghost ck = c.keys@;
    let ghost t = p.start_ts;
    proof { lemma_extends_refl(h0); }
    // the prewrite
    let snap_p = e.snapshot();
    let ghost sp = snap_p;
    let rp = <Prewrite as WriteCommand<E::Snap, L>>::process_write(p, snap_p, cp);
    let ghost rpg = rp;
    let wp = match rp { Ok(w) => w, Err(err) => { return Err(err); } };
    if wp.to_be_write.modifies.len() == 0 {
        // nothing written (roadmap §3.5, the second branch)
        e.complete(Ghost(h0));
    } else {
        let ghost (ms, sP, oP) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
            #[trigger] prewrite_chain(v0, muts::<Optimistic>(ms), pp.start_ts, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, states, outs)
            && ms.to_multiset() == pp.mutations@.to_multiset()
            && (exists|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm))
            && wp.to_be_write.modifies@ == states.last();
        let ghost perm = choose|perm: Seq<int>| #[trigger] permuted(pp.mutations@, ms, perm);
        let ghost np = ms.len() as int;
        let ghost log1 = prewrite_log(cfg, h0, v0, ms, t, oP, np);
        proof {
            lemma_muts_optimistic(ms);
            lemma_muts_hosted_perm(cfg, i, pp.mutations@, ms, perm, t.0 as int);
            assert forall|j: int| 0 <= j < ms.len() implies fresh_start(replay(h0), kid((#[trigger] ms[j]).spec_key().0@), t.0 as int) by {
                assert(ms[j] == pp.mutations@[perm[j]]);
            }
            lemma_prewrite_segments(cfg, i, h0, v0, ms, t, pp.primary@, pp.lock_ttl, pp.txn_size, pp.min_commit_ts, pp.ctx.txn_source, sP, oP, np);
            lemma_prewrite_log_extends(cfg, h0, v0, ms, t, oP, np);
            assert(sP.last() == sP[np]);
        }
        let WriteResult { to_be_write: batch_p, .. } = wp;
        let _receipt_p = e.write(batch_p, Ghost(log1));
    }
    let ghost log1 = e.log();
    let ghost v1 = e.view();
    proof {
        assert(store_inv(cfg, i, log1, v1));
        assert(extends(h0, log1));
        assert(commit_ready(cfg, i, log1, cg));
        lemma_commit_gate(cfg, i, log1, cg, v1);
    }
    // the commit
    let snap_c = e.snapshot();
    let ghost sc = snap_c;
    let rc = <Commit as WriteCommand<E::Snap, L>>::process_write(c, snap_c, cc);
    let ghost rcg = rc;
    let wc = match rc { Ok(w) => w, Err(err) => { return Err(err); } };
    let ghost (sC, oC) = choose|states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
        #[trigger] commit_chain(v1, ck, cg.lock_ts, cg.commit_ts, states, outs) && wc.to_be_write.modifies@ == states.last().modifies@;
    let ghost nc = ck.len() as int;
    let ghost log2 = commit_log(cfg, log1, ck, cg.lock_ts.0 as int, cg.commit_ts.0 as int, oC, nc);
    proof {
        lemma_commit_segments(cfg, i, log1, v1, ck, cg.lock_ts, cg.commit_ts, sC, oC, nc);
        lemma_commit_log_extends(cfg, log1, ck, cg.lock_ts.0 as int, cg.commit_ts.0 as int, oC, nc);
        lemma_extends_trans(h0, log1, log2);
        assert(sC.last() == sC[nc]);
    }
    let WriteResult { to_be_write: batch_c, .. } = wc;
    let _receipt_c = e.write(batch_c, Ghost(log2));
    Ok(())
}

} // verus!
