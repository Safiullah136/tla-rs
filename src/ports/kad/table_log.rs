//! [port, K3] The routing table's segments (docs/ghost-log/libp2p/coupling.md §5, K3-8). Port-owned file, no
//! upstream counterpart.
//!
//! The table changes in two ways the code does not announce as protocol actions: a bucket applies its
//! pending candidate whenever it is looked up (`KBucketsTable::entry`, `bucket`, the closest-keys iterator),
//! and the entry API changes one bucket at a time. Both are one-bucket changes; this file turns a one-bucket
//! change the code's contracts describe into the segment that logs it, proved once for every call site.
use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;
use crate::protocol::Kademlia::node as snode;
use crate::protocol::Kademlia::routing as sr;
use crate::protocol::Kademlia::ghost_log as gl;

verus! {

broadcast use gl::lemma_local_seg_grows, gl::lemma_full_seg_grows; // [H] every segment extends the log

/// What applying a bucket's pending candidate at the reading `gnow` can do to the spec's bucket (`cap`: the
/// bucket's capacity); `kbucket::bucket::pending_applied` without the code's result.
pub open spec fn maint(ob: spec::Bucket, nb: spec::Bucket, gnow: nat, cap: nat) -> bool {
    ||| nb == ob
    ||| (ob.pending matches Some(pe) && pe.deadline <= gnow && nb.pending is None && !ob.entries.contains_key(pe.peer) && {
            ||| nb.entries == ob.entries
            ||| exists|v: spec::PeerId| #[trigger] ob.entries.contains_key(v) && !ob.entries[v]
                    && nb.entries == ob.entries.remove(v).insert(pe.peer, pe.connected)
            ||| (nb.entries == ob.entries.insert(pe.peer, pe.connected) && ob.entries.dom().len() < cap)
        })
}

/// The step that logs a bucket's maintenance.
pub open spec fn maint_step(ob: spec::Bucket, nb: spec::Bucket, b: nat) -> snode::Step {
    if nb.entries == ob.entries {
        snode::Step::DropPending { bucket: b }
    } else if nb.entries == ob.entries.insert(ob.pending.unwrap().peer, ob.pending.unwrap().connected) {
        snode::Step::JoinPending { bucket: b }
    } else {
        let pe = ob.pending.unwrap();
        snode::Step::ApplyPending { bucket: b, victim: choose|v: spec::PeerId| #[trigger] ob.entries.contains_key(v)
            && !ob.entries[v] && nb.entries == ob.entries.remove(v).insert(pe.peer, pe.connected) }
    }
}

/// The node after bucket `b` becomes `nb`: unchanged if it already is.
pub open spec fn with_bucket(s: snode::Node, b: nat, nb: spec::Bucket) -> snode::Node {
    if nb == sr::bkt(s, b) { s } else { sr::set_bkt(s, b, nb) }
}

/// The log after bucket `b` becomes `nb` at `now`: no segment if it already is, else one segment.
pub open spec fn bucket_log(id: spec::PeerId, log: Seq<gl::Entry>, b: nat, nb: spec::Bucket, now: nat, step: snode::Step)
    -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    if nb == sr::bkt(s, b) { log } else { gl::local_seg(log, now, seq![gl::Field::Table(s.table.insert(b, nb))], step) }
}

/// One `Set` of the table is the step's `set_bkt`.
proof fn lemma_one_set(s: snode::Node, b: nat, nb: spec::Bucket)
    ensures gl::apply_sets(s, seq![gl::Field::Table(s.table.insert(b, nb))]) == sr::set_bkt(s, b, nb),
{
    let fs = seq![gl::Field::Table(s.table.insert(b, nb))];
    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last()) == s);
    assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs.last()));
}

/// A bucket change that is one step of the spec, logged.
pub proof fn lemma_bucket_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, b: nat, nb: spec::Bucket, now: nat,
    step: snode::Step)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        nb != sr::bkt(gl::replay(id, log), b) ==> snode::node_step(c, now, gl::replay(id, log),
            sr::set_bkt(gl::replay(id, log), b, nb), None, Set::<spec::Packet>::empty(), step),
    ensures
        gl::log_inv(c, id, bucket_log(id, log, b, nb, now, step)),
        gl::fully_closed(bucket_log(id, log, b, nb, now, step)),
        gl::replay(id, bucket_log(id, log, b, nb, now, step)) == with_bucket(gl::replay(id, log), b, nb),
{
    let s = gl::replay(id, log);
    if nb != sr::bkt(s, b) {
        let fs = seq![gl::Field::Table(s.table.insert(b, nb))];
        lemma_one_set(s, b, nb);
        gl::lemma_local_seg(c, id, log, now, fs, step);
    }
}

/// Replacing an entry is not joining.
proof fn lemma_evict_not_join(m: Map<spec::PeerId, bool>, p: spec::PeerId, c: bool, v: spec::PeerId)
    requires m.contains_key(v), !m.contains_key(p),
    ensures m.remove(v).insert(p, c) != m.insert(p, c),
{
    assert(m.insert(p, c).contains_key(v));
    assert(!m.remove(v).insert(p, c).contains_key(v));
}

/// A bucket's maintenance, logged.
pub proof fn lemma_maint_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, b: nat, nb: spec::Bucket, gnow: nat,
    cap: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        maint(sr::bkt(gl::replay(id, log), b), nb, gnow, cap),
        cap == c.bucket_size, // the bucket's capacity is the model's (failure-log #8)
    ensures ({
        let step = maint_step(sr::bkt(gl::replay(id, log), b), nb, b);
        &&& gl::log_inv(c, id, bucket_log(id, log, b, nb, gnow, step))
        &&& gl::fully_closed(bucket_log(id, log, b, nb, gnow, step))
        &&& gl::replay(id, bucket_log(id, log, b, nb, gnow, step)) == with_bucket(gl::replay(id, log), b, nb)
    }),
{
    let s = gl::replay(id, log);
    let ob = sr::bkt(s, b);
    let step = maint_step(ob, nb, b);
    if nb != ob {
        let pe = ob.pending.unwrap();
        if nb.entries == ob.entries {
            assert(nb == (spec::Bucket { pending: None, ..ob }));
        } else if nb.entries == ob.entries.insert(pe.peer, pe.connected) {
            // the candidate joins a bucket with room (failure-log #7)
            assert(nb == (spec::Bucket { entries: nb.entries, pending: None }));
            if !(ob.entries.dom().len() < cap) {
                let v = choose|v: spec::PeerId| #[trigger] ob.entries.contains_key(v) && !ob.entries[v]
                    && nb.entries == ob.entries.remove(v).insert(pe.peer, pe.connected);
                lemma_evict_not_join(ob.entries, pe.peer, pe.connected, v);
            }
            assert(ob.entries.dom().len() < c.bucket_size);
        } else {
            assert(nb == (spec::Bucket { entries: nb.entries, pending: None }));
        }
    }
    lemma_bucket_log(c, id, log, b, nb, gnow, step);
}

/// What `with_bucket` does to the table: bucket `b` reads `nb`, every other bucket is unchanged, and `b` is in the
/// table's domain afterwards iff it was or the bucket changed.
pub proof fn lemma_with_bucket(s: snode::Node, b: nat, nb: spec::Bucket)
    ensures
        with_bucket(s, b, nb) == (snode::Node { table: with_bucket(s, b, nb).table, ..s }),
        sr::bkt(with_bucket(s, b, nb), b) == nb,
        forall|b2: nat| b2 != b ==> #[trigger] sr::bkt(with_bucket(s, b, nb), b2) == sr::bkt(s, b2),
        forall|b2: nat| #[trigger] with_bucket(s, b, nb).table.contains_key(b2)
            <==> (s.table.contains_key(b2) || (b2 == b && nb != sr::bkt(s, b))),
{
}

/// The node after buckets `0..n` become `nbs[j]`.
pub open spec fn with_buckets(s: snode::Node, nbs: Seq<spec::Bucket>, n: nat) -> snode::Node
    decreases n,
{
    if n == 0 { s } else { with_bucket(with_buckets(s, nbs, (n - 1) as nat), (n - 1) as nat, nbs[n - 1]) }
}

/// The log after buckets `0..n` become `nbs[j]` at the readings `gs[j]`: one segment per changed bucket.
pub open spec fn buckets_log(id: spec::PeerId, log: Seq<gl::Entry>, nbs: Seq<spec::Bucket>, gs: Seq<nat>, n: nat)
    -> Seq<gl::Entry>
    decreases n,
{
    if n == 0 { log } else {
        let l = buckets_log(id, log, nbs, gs, (n - 1) as nat);
        let j = (n - 1) as nat;
        bucket_log(id, l, j, nbs[j as int], gs[j as int], maint_step(sr::bkt(gl::replay(id, l), j), nbs[j as int], j))
    }
}

/// What `with_buckets` does to the table.
pub proof fn lemma_with_buckets(s: snode::Node, nbs: Seq<spec::Bucket>, n: nat)
    requires n <= nbs.len(),
    ensures
        with_buckets(s, nbs, n) == (snode::Node { table: with_buckets(s, nbs, n).table, ..s }),
        forall|b: nat| b < n ==> #[trigger] sr::bkt(with_buckets(s, nbs, n), b) == nbs[b as int],
        forall|b: nat| b >= n ==> #[trigger] sr::bkt(with_buckets(s, nbs, n), b) == sr::bkt(s, b),
        forall|b: nat| #[trigger] with_buckets(s, nbs, n).table.contains_key(b)
            <==> (s.table.contains_key(b) || (b < n && nbs[b as int] != sr::bkt(s, b))),
    decreases n,
{
    if n > 0 {
        let j = (n - 1) as nat;
        let s1 = with_buckets(s, nbs, j);
        lemma_with_buckets(s, nbs, j);
        lemma_with_bucket(s1, j, nbs[j as int]);
        assert(sr::bkt(s1, j) == sr::bkt(s, j));
    }
}

/// Every bucket's maintenance, logged in bucket order.
pub proof fn lemma_buckets_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, nbs: Seq<spec::Bucket>, gs: Seq<nat>,
    n: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log), n <= nbs.len(), n <= gs.len(),
        forall|j: int| 0 <= j < n ==> #[trigger] maint(sr::bkt(gl::replay(id, log), j as nat), nbs[j], gs[j], c.bucket_size),
    ensures
        gl::log_inv(c, id, buckets_log(id, log, nbs, gs, n)),
        gl::fully_closed(buckets_log(id, log, nbs, gs, n)),
        gl::log_grows(log, buckets_log(id, log, nbs, gs, n)),
        gl::replay(id, buckets_log(id, log, nbs, gs, n)) == with_buckets(gl::replay(id, log), nbs, n),
        crate::ports::kad::surface::inputs::quiet(log, buckets_log(id, log, nbs, gs, n)), // [IOMatch-in] maintenance consumes no packet
    decreases n,
{
    if n > 0 {
        let j = (n - 1) as nat;
        let l = buckets_log(id, log, nbs, gs, j);
        lemma_buckets_log(c, id, log, nbs, gs, j);
        lemma_with_buckets(gl::replay(id, log), nbs, j);
        assert(sr::bkt(gl::replay(id, l), j) == sr::bkt(gl::replay(id, log), j));
        assert(maint(sr::bkt(gl::replay(id, log), j), nbs[j as int], gs[j as int], c.bucket_size));
        lemma_maint_log(c, id, l, j, nbs[j as int], gs[j as int], c.bucket_size);
        lemma_bucket_log_quiet(id, l, j, nbs[j as int], gs[j as int],
            maint_step(sr::bkt(gl::replay(id, l), j), nbs[j as int], j)); // [IOMatch-in]
        crate::ports::kad::surface::inputs::lemma_quiet_trans(log, l, buckets_log(id, log, nbs, gs, n));
    } else {
        crate::ports::kad::surface::inputs::lemma_quiet_refl(log);
    }
}

/// [IOMatch-in] One bucket's segment, if any, consumes no packet.
pub proof fn lemma_bucket_log_quiet(id: spec::PeerId, log: Seq<gl::Entry>, b: nat, nb: spec::Bucket, now: nat, step: snode::Step)
    ensures crate::ports::kad::surface::inputs::quiet(log, bucket_log(id, log, b, nb, now, step)), gl::log_grows(log, bucket_log(id, log, b, nb, now, step)),
{
    let s = gl::replay(id, log);
    if nb == sr::bkt(s, b) {
        crate::ports::kad::surface::inputs::lemma_quiet_refl(log);
    } else {
        let fs = seq![gl::Field::Table(s.table.insert(b, nb))];
        crate::ports::kad::surface::inputs::lemma_local_seg_quiet(log, now, fs, step);
        gl::lemma_local_seg_grows(log, now, fs, step);
    }
}

/// [IOMatch-in] An entry's change, if any, consumes no packet.
pub proof fn lemma_op_log_quiet(id: spec::PeerId, log: Seq<gl::Entry>, b: nat, nb: spec::Bucket, man: Set<spec::PeerId>, now: nat,
    step: snode::Step)
    ensures crate::ports::kad::surface::inputs::quiet(log, op_log(id, log, b, nb, man, now, step)), gl::log_grows(log, op_log(id, log, b, nb, man, now, step)),
{
    let s = gl::replay(id, log);
    if nb == sr::bkt(s, b) && man == s.manual {
        crate::ports::kad::surface::inputs::lemma_quiet_refl(log);
    } else {
        let fs = seq![gl::Field::Table(s.table.insert(b, nb)), gl::Field::Manual(man)];
        crate::ports::kad::surface::inputs::lemma_local_seg_quiet(log, now, fs, step);
        gl::lemma_local_seg_grows(log, now, fs, step);
    }
}

/// The node after bucket `b` becomes `nb` and the application's peers become `man`: unchanged if both already are.
pub open spec fn with_op(s: snode::Node, b: nat, nb: spec::Bucket, man: Set<spec::PeerId>) -> snode::Node {
    if nb == sr::bkt(s, b) && man == s.manual { s } else { snode::Node { manual: man, ..sr::set_bkt(s, b, nb) } }
}

/// The log after an entry's change at `now`: bucket `b` becomes `nb` and the application's peers `man`, as `step`;
/// no segment if nothing changes.
pub open spec fn op_log(id: spec::PeerId, log: Seq<gl::Entry>, b: nat, nb: spec::Bucket, man: Set<spec::PeerId>, now: nat,
    step: snode::Step) -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    if nb == sr::bkt(s, b) && man == s.manual { log }
    else { gl::local_seg(log, now, seq![gl::Field::Table(s.table.insert(b, nb)), gl::Field::Manual(man)], step) }
}

/// An entry's change that is one step of the spec, logged.
pub proof fn lemma_op_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, b: nat, nb: spec::Bucket,
    man: Set<spec::PeerId>, now: nat, step: snode::Step)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        !(nb == sr::bkt(gl::replay(id, log), b) && man == gl::replay(id, log).manual) ==> snode::node_step(c, now,
            gl::replay(id, log), snode::Node { manual: man, ..sr::set_bkt(gl::replay(id, log), b, nb) }, None,
            Set::<spec::Packet>::empty(), step),
    ensures
        gl::log_inv(c, id, op_log(id, log, b, nb, man, now, step)),
        gl::fully_closed(op_log(id, log, b, nb, man, now, step)),
        gl::replay(id, op_log(id, log, b, nb, man, now, step)) == with_op(gl::replay(id, log), b, nb, man),
{
    let s = gl::replay(id, log);
    if !(nb == sr::bkt(s, b) && man == s.manual) {
        let fs = seq![gl::Field::Table(s.table.insert(b, nb)), gl::Field::Manual(man)];
        assert(fs.drop_last().drop_last() =~= Seq::<gl::Field>::empty());
        assert(fs.drop_last() =~= seq![fs[0]]);
        assert(gl::apply_sets(s, fs.drop_last().drop_last()) == s);
        assert(gl::apply_sets(s, fs.drop_last()) == gl::apply_set(s, fs[0]));
        assert(gl::apply_sets(s, fs) == gl::apply_set(gl::apply_set(s, fs[0]), fs[1]));
        gl::lemma_local_seg(c, id, log, now, fs, step);
    }
}

/// What `with_op` does to the table.
pub proof fn lemma_with_op(s: snode::Node, b: nat, nb: spec::Bucket, man: Set<spec::PeerId>)
    ensures
        with_op(s, b, nb, man) == (snode::Node { table: with_op(s, b, nb, man).table, manual: man, ..s }),
        sr::bkt(with_op(s, b, nb, man), b) == nb,
        forall|b2: nat| b2 != b ==> #[trigger] sr::bkt(with_op(s, b, nb, man), b2) == sr::bkt(s, b2),
        forall|b2: nat| #[trigger] with_op(s, b, nb, man).table.contains_key(b2)
            ==> (s.table.contains_key(b2) || b2 == b),
        forall|b2: nat| #[trigger] s.table.contains_key(b2) ==> with_op(s, b, nb, man).table.contains_key(b2),
        !with_op(s, b, nb, man).table.contains_key(b) ==> nb == sr::bkt(s, b),
{
}

/// Two maintenances are one: once a bucket has applied or dropped its candidate, it has none left to apply.
pub proof fn lemma_maint_compose(a: spec::Bucket, b: spec::Bucket, c: spec::Bucket, g1: nat, g2: nat, cap: nat)
    requires maint(a, b, g1, cap), maint(b, c, g2, cap),
    ensures maint(a, c, if b == a { g2 } else { g1 }, cap),
{
    if b != a {
        assert(b.pending is None);
        assert(c == b);
    }
}

/// A bucket is its own maintenance.
pub proof fn lemma_maint_refl(a: spec::Bucket, g: nat, cap: nat)
    ensures maint(a, a, g, cap),
{
}

} // verus!
