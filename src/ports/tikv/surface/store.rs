//! [T-slice] The store contract (roadmap §3.3, §3.5, §3.6 (b)): the host trait `Engine` the drivers run on. A
//! store carries its history `H` (the node log) and its applied view; a snapshot reads the applied view at one
//! effect boundary, so it is a certified prefix of `H` (`store_inv`); the write-effect event applies a batch and,
//! in the same event, appends the batch's certified segments to `H` (the trusted append, with the Couple as its
//! obligation); a completion without a write appends the segments alone; a read's snapshot appends the read's
//! segment, which the view determines (`read_log`); the receipt of an effect is evidence that the effect is in the
//! store's history. Declared, not implemented: a host trait in the index's sense, as `Snapshot`.

use vstd::prelude::*;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay, log_inv, fully_closed, action_seg, lemma_action_seg, local_apply, local_cert};
use crate::ports::tikv::surface::codec::{kid, is_encoded, dec_key};
use crate::ports::tikv::surface::views::{MvccView, lock_at, view_ok, is_newest_data, no_data_below};
use crate::ports::tikv::surface::couple::{mine, couple, store_facts, view_after, read_ev, read_of, read_label, lemma_read_cert};
use crate::ports::tikv::surface::segments::extends;
use crate::ports::tikv::storage::kv::{Snapshot, WriteData};
use crate::ports::tikv::txn_types::{Key, Lock, LockType, TimeStamp, TsSet, ts_set_has, lock_lets_through};

verus! {

/// The store's invariant: its history is certified and its applied view represents the history's replay, with the
/// facts the certificates read (`store_facts`).
pub open spec fn store_inv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView) -> bool {
    &&& log_inv(cfg, i, log) && fully_closed(log)
    &&& view_ok(v)
    &&& couple(cfg, i, v, replay(log))
    &&& store_facts(cfg, i, replay(log))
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
pub trait Engine: Sized {
    type Snap: Snapshot;

    /// The configuration and the store's index in it.
    spec fn cfg(&self) -> TCfg;
    spec fn id(&self) -> int;
    /// The history `H` (the node log).
    spec fn log(&self) -> Seq<Entry>;
    /// The applied view.
    spec fn view(&self) -> MvccView;

    /// A snapshot: the applied view at one effect boundary (a certified prefix, with `store_inv`).
    fn snapshot(&self) -> (s: Self::Snap)
        ensures s.mvcc_view() == self.view();

    /// A read's snapshot: the same, and the read's segment appended to the history when the view admits the read
    /// (the read's one-step window, roadmap §3.5).
    fn read_snapshot(&mut self, key: &Key, ts: TimeStamp) -> (s: Self::Snap)
        ensures
            s.mvcc_view() == old(self).view(),
            self.view() == old(self).view(), self.cfg() == old(self).cfg(), self.id() == old(self).id(),
            self.log() == read_log(old(self).cfg(), old(self).log(), old(self).view(), *key, ts);

    /// The write-effect event: the batch is applied atomically and the certified history that explains it becomes
    /// the store's (the trusted append of roadmap §3.3, with the Couple as its obligation).
    fn write(&mut self, batch: WriteData, log2: Ghost<Seq<Entry>>) -> (r: Ghost<Receipt>)
        requires
            extends(old(self).log(), log2@),
            store_inv(old(self).cfg(), old(self).id(), log2@, view_after(old(self).view(), batch.modifies@)),
        ensures
            self.log() == log2@, self.view() == view_after(old(self).view(), batch.modifies@),
            self.cfg() == old(self).cfg(), self.id() == old(self).id(),
            r@.log == log2@, r@.view == self.view();

    /// A completion without a write (roadmap §3.5, the second branch): the segments alone are appended.
    fn complete(&mut self, log2: Ghost<Seq<Entry>>)
        requires
            extends(old(self).log(), log2@),
            store_inv(old(self).cfg(), old(self).id(), log2@, old(self).view()),
        ensures
            self.log() == log2@, self.view() == old(self).view(),
            self.cfg() == old(self).cfg(), self.id() == old(self).id();

    /// The receipt (the `on_applied` callback): evidence that the effect is in the store's history.
    fn applied(&self, r: Ghost<Receipt>)
        ensures extends(r@.log, self.log());
}

} // verus!
