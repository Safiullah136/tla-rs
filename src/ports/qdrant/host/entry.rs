//! [QD5b, QD5c] lib/storage/src/content_manager/consensus_manager.rs at the pin: `apply_entries` and
//! `apply_entries_impl` (the committed entries applied in index order) and `apply_normal_entry` (one committed normal
//! entry applied and its waiting clients answered). Port changes are marked `[port, QT-Hn]` (port-audit.md, QD5b and
//! QD5c). `apply_conf_change_entry` is not in QD5 (R1: a fixed peer set) and stays trusted.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::p3::*;
use super::events;
use super::events::Event;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::support_specs::clone_result;
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::ports::raftrs::eraftpb::{Entry as RaftEntry, EntryType};
use crate::ports::raftrs::raw_node::RawNode;
use crate::ports::raftrs::storage::Storage;
use crate::ports::qdrant::log;
use crate::protocol::Qdrant::model as qm;
use super::agreement::*; // [QD9]
use crate::protocol::Qdrant::dist::AMsg;
use crate::protocol::Qdrant::dist_log::{pnode, sent_rec, al_apply};

verus! {

/// [port, QT-H8] `ConsensusOperations::try_from(&RaftEntry)` (`serde_cbor::from_slice` of the entry's data) and the
/// `?` conversion of its error (`From<serde_cbor::Error> for StorageError`, a service error). Trusted: serde_cbor.
#[verifier::external_body]
pub fn operation_of_entry(entry: &RaftEntry) -> (r: StorageResult<ConsensusOperations>)
    ensures
        r is Ok ==> spec_entry_op(entry.data@) == Some(r.unwrap()),
        r is Err ==> spec_entry_op(entry.data@) is None && r->Err_0 is ServiceError,
{
    unimplemented!("serde_cbor stays with the host")
}

/// [QD5c] The operation a committed entry contributes to the history: a non-empty normal entry whose data decode to an
/// operation that is not a peer change (`apply_normal_entry` appends its segment); nothing otherwise.
pub open spec fn op_at(w: ConsensusOpWal, i: u64) -> Seq<ConsensusOperations> {
    match spec_wal_entry(w, i) {
        Some(e) => if e.data@.len() > 0 && e.entry_type == EntryType::EntryNormal {
            match spec_entry_op(e.data@) {
                Some(o) => if o is AddPeer || o is RemovePeer { Seq::empty() } else { seq![o] },
                None => Seq::empty(),
            }
        } else {
            Seq::empty()
        },
        None => Seq::empty(),
    }
}

/// The operations the entries at raft indices `lo` up to `hi` (excluded) contribute, in index order.
pub open spec fn entry_ops(w: ConsensusOpWal, lo: int, hi: int) -> Seq<ConsensusOperations>
    decreases hi - lo,
{
    if hi <= lo || hi - 1 > u64::MAX { Seq::empty() } else { entry_ops(w, lo, hi - 1) + op_at(w, (hi - 1) as u64) }
}

/// The history's operations.
pub open spec fn ops(h: Seq<Seg>) -> Seq<ConsensusOperations> {
    h.map_values(|s: Seg| s.op)
}

/// Scope (R1, 3a): no configuration-change entry in the queued range (the peer set is fixed).
pub open spec fn no_conf_changes(w: ConsensusOpWal, q: EntryApplyProgressQueue) -> bool {
    match q.0 {
        Some((first, last)) => forall|i: u64| first <= i <= last && #[trigger] spec_wal_entry(w, i) is Some
            ==> spec_wal_entry(w, i).unwrap().entry_type != EntryType::EntryConfChangeV2,
        None => true,
    }
}

/// [port, QT17] `anyhow!("Unexpected entry type: {ty:?}")`, as a service error (QT-H10)
#[verifier::external_body]
fn err_unexpected_entry_type(ty: EntryType) -> (r: StorageError)
    ensures r is ServiceError,
{
    StorageError::service_error(format!("Unexpected entry type: {ty:?}"))
}

impl<C: CollectionContainer> ConsensusManager<C> {
    /// Process the consensus operation, which are already committed.
    /// If return Error - consensus should be stopped with error.
    /// Return `true` if consensus should be stopped (peer removed)
    /// Return `false` if everything is ok.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_entries<T: Storage>(
        &mut self, // [port, QT-H1] `&self`
        raw_node: &mut RawNode<T>,
    ) -> (r: StorageResult<bool>) // [port, QT-H10] `anyhow::Result<bool>`
        requires
            old(self).persistent.apply_progress_queue.0 is Some
                ==> old(self).persistent.apply_progress_queue.0.unwrap().1 < u64::MAX, // [QD5c] raft indices
        ensures
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            final(self).wal == old(self).wal,
            final(self).log@@.view0 == old(self).log@@.view0,
            old(self).log@@.history.is_prefix_of(final(self).log@@.history), // [QD5c] the history only grows
            // [QD5c] the node's invariant, with no configuration change in the queued range (R1)
            old(self).node_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).node_inv(),
            // [QD5c] every queued entry applied: the history gained their operations, in index order
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some ==> {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                ops(final(self).log@@.history) == ops(old(self).log@@.history) + entry_ops(old(self).wal, first as int, last + 1)
            },
            // [QD5d] the event log, with no configuration change in range (R1): it grows, and a full pass keeps the
            // node's invariant over it
            final(self).events@@.h0 == old(self).events@@.h0,
            no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> old(self).events@@.ev.is_prefix_of(final(self).events@@.ev),
            r is Ok && old(self).events_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).events_inv(),
            // [QD5c-3] P3's run: the node's storage ends at the run of the queued entries' operations
            old(self).host_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some && r == Ok::<bool, StorageError>(false) && ({
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                super::p3::p3_scoped(hview(old(self).storage()), old(self).toc.spec_node_context(),
                    entry_ops(old(self).wal, first as int, last + 1))
            }) ==> final(self).host_inv() && hview(final(self).storage()) == {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                super::p3::p3_run(hview(old(self).storage()), old(self).toc.spec_node_context(),
                    entry_ops(old(self).wal, first as int, last + 1))
            },
            // [QD9] the agreement log, with no configuration change in range (R1): its coupling is kept; the flag
            // only falls; after a full pass that left it live, it gained the queued entries' operations, in order
            old(self).agree_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).agree_inv(),
            agree_step(old(self).agree, final(self).agree),
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some && final(self).agree.live@@ ==> {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                pnode(final(self).agree.log@).ops == pnode(old(self).agree.log@).ops + entry_ops(old(self).wal, first as int, last + 1)
            },
    {
        let result = self.apply_entries_impl(raw_node);

        // Consensus reapplies a failed entry after restart.
        //
        // The handler or action applier may have persisted only part of the operation,
        // while the in-memory state machine has applied it completely.
        // Reload the state those writes left behind before planning the retry.
        if result.is_err() {
            self.invalidate_state_machine();
        }

        result
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn apply_entries_impl<T: Storage>(
        &mut self, // [port, QT-H1] `&self`
        raw_node: &mut RawNode<T>,
    ) -> (r: StorageResult<bool>) // [port, QT-H10] `anyhow::Result<bool>`
        requires
            old(self).persistent.apply_progress_queue.0 is Some
                ==> old(self).persistent.apply_progress_queue.0.unwrap().1 < u64::MAX,
        ensures
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            final(self).wal == old(self).wal,
            final(self).log@@.view0 == old(self).log@@.view0,
            old(self).log@@.history.is_prefix_of(final(self).log@@.history),
            old(self).node_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).node_inv(),
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some ==> {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                ops(final(self).log@@.history) == ops(old(self).log@@.history) + entry_ops(old(self).wal, first as int, last + 1)
            },
            // [QD5d] the event log, with no configuration change in range (R1): it grows, and a full pass keeps the
            // node's invariant over it
            final(self).events@@.h0 == old(self).events@@.h0,
            no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> old(self).events@@.ev.is_prefix_of(final(self).events@@.ev),
            r is Ok && old(self).events_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).events_inv(),
            // [QD5c-3] P3's run: the node's storage ends at the run of the queued entries' operations
            old(self).host_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some && r == Ok::<bool, StorageError>(false) && ({
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                super::p3::p3_scoped(hview(old(self).storage()), old(self).toc.spec_node_context(),
                    entry_ops(old(self).wal, first as int, last + 1))
            }) ==> final(self).host_inv() && hview(final(self).storage()) == {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                super::p3::p3_run(hview(old(self).storage()), old(self).toc.spec_node_context(),
                    entry_ops(old(self).wal, first as int, last + 1))
            },
            // [QD9] the agreement log, with no configuration change in range (R1): its coupling is kept; the flag
            // only falls; after a full pass that left it live, it gained the queued entries' operations, in order
            old(self).agree_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).agree_inv(),
            agree_step(old(self).agree, final(self).agree),
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some && final(self).agree.live@@ ==> {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                pnode(final(self).agree.log@).ops == pnode(old(self).agree.log@).ops + entry_ops(old(self).wal, first as int, last + 1)
            },
    {
        let ghost m0 = *self;
        let ghost q0 = self.persistent.apply_progress_queue;
        let ghost scoped = no_conf_changes(self.wal, q0);
        let ghost ctx = self.toc.spec_node_context();
        let ghost h0 = hview(self.storage());
        let ghost p3c = self.host_inv() && scoped && q0.0 is Some && super::p3::p3_scoped(h0, ctx,
            entry_ops(self.wal, q0.0.unwrap().0 as int, q0.0.unwrap().1 + 1)); // [QD5c-3]
        self.persistent.save_if_dirty()?; // [port, QT-H10] `.context(..)` dropped
        proof {
            if q0.0 is Some {
                let (first, last) = q0.0.unwrap();
                assert(entry_ops(m0.wal, first as int, first as int) == Seq::<ConsensusOperations>::empty());
                assert(ops(m0.log@@.history) + Seq::<ConsensusOperations>::empty() =~= ops(m0.log@@.history));
            }
            assert(m0.log@@.history.is_prefix_of(self.log@@.history)) by {
                assert(self.log@@.history =~= m0.log@@.history);
            }
            // [QD9]
            assert(m0.agree.log@@.is_prefix_of(self.agree.log@@));
            assert(pnode(m0.agree.log@).ops + Seq::<ConsensusOperations>::empty() =~= pnode(m0.agree.log@).ops);
        }

        loop
            invariant
                m0 == *old(self),
                self.toc.spec_node_context() == m0.toc.spec_node_context(),
                self.wal == m0.wal,
                self.log@@.view0 == m0.log@@.view0,
                m0.log@@.history.is_prefix_of(self.log@@.history),
                q0 == m0.persistent.apply_progress_queue,
                scoped == no_conf_changes(m0.wal, q0),
                // the queue only moves its cursor, inside the first range
                q0.0 is None ==> self.persistent.apply_progress_queue.0 is None,
                q0.0 is Some ==> self.persistent.apply_progress_queue.0 is Some && {
                    let (first, last) = q0.0.unwrap();
                    let (cur, l) = self.persistent.apply_progress_queue.0.unwrap();
                    &&& l == last && first <= cur && (cur <= last + 1 || cur == first) && last < u64::MAX
                    &&& scoped ==> ops(self.log@@.history) == ops(m0.log@@.history) + entry_ops(m0.wal, first as int, cur as int)
                    // [QD9]
                    &&& scoped && self.agree.live@@ ==> pnode(self.agree.log@).ops == pnode(m0.agree.log@).ops + entry_ops(m0.wal, first as int, cur as int)
                },
                // [QD9]
                m0.agree_inv() && scoped ==> self.agree_inv(),
                agree_step(m0.agree, self.agree),
                m0.node_inv() && scoped ==> self.node_inv(),
                // [QD5d]
                self.events@@.h0 == m0.events@@.h0,
                scoped ==> m0.events@@.ev.is_prefix_of(self.events@@.ev),
                m0.events_inv() && scoped ==> self.events_inv(),
                // [QD5c-3]
                ctx == m0.toc.spec_node_context(),
                h0 == hview(m0.storage()),
                p3c == (m0.host_inv() && scoped && q0.0 is Some && super::p3::p3_scoped(h0, ctx,
                    entry_ops(m0.wal, q0.0.unwrap().0 as int, q0.0.unwrap().1 + 1))),
                p3c ==> self.host_inv() && hview(self.storage()) == super::p3::p3_run(h0, ctx,
                    entry_ops(m0.wal, q0.0.unwrap().0 as int, self.persistent.apply_progress_queue.0.unwrap().0 as int)),
            ensures
                // [QD5c] the loop ends when the cursor passed the last queued entry
                q0.0 is Some ==> self.persistent.apply_progress_queue.0.unwrap().0 > q0.0.unwrap().1,
            decreases (match self.persistent.apply_progress_queue.0 {
                Some((c, l)) => if c > l { 0int } else { l - c + 1 },
                None => 0int,
            }),
        {
            let unapplied_index = self.persistent.current_unapplied_entry();

            let Some(entry_index) = unapplied_index else {
                break;
            };

            log::debug!("Applying committed entry with index {entry_index}");

            let entry = self.wal.entry(entry_index)?; // [port, QT-H10] `.lock()` (QT-H1) and `.context(..)` dropped

            // [port, QT-H2] `let apply_started = Instant::now();`: diagnostics, dropped
            let ghost before = *self;

            let stop_consensus: bool = if entry.data.is_empty() {
                // Empty entry, when the peer becomes Leader it will send an empty entry.
                false
            } else {
                match entry.get_entry_type() {
                    EntryType::EntryNormal => {
                        let operation_result = self.apply_normal_entry(&entry);
                        proof { lemma_agree_step_trans(m0.agree, before.agree, self.agree); } // [QD9]
                        proof { // [QD5c-3] a completed application moves the compared part by the run's next step
                            if p3c && (operation_result is Ok || !(operation_result->Err_0 is ServiceError)) {
                                let (first, last) = q0.0.unwrap();
                                let w = m0.wal;
                                let o = spec_entry_op(entry.data@).unwrap();
                                assert(spec_wal_entry(w, entry_index) == Some(entry));
                                assert(entry.entry_type != EntryType::EntryConfChangeV2);
                                assert(op_at(w, entry_index) =~= seq![o]);
                                let pre_ops = entry_ops(w, first as int, entry_index as int);
                                assert(entry_ops(w, first as int, entry_index as int + 1) =~= pre_ops.push(o));
                                super::p3::lemma_entry_ops_split(w, first as int, entry_index as int + 1, last + 1);
                                super::p3::lemma_p3_scoped_prefix(h0, ctx, entry_ops(w, first as int, entry_index as int + 1),
                                    entry_ops(w, entry_index as int + 1, last + 1));
                                super::p3::lemma_p3_run_push(h0, ctx, pre_ops, o, before.storage());
                            }
                        }

                        match operation_result {
                            Ok(status) => {
                                log::debug!(
                                    "Successfully applied consensus operation entry. \
                                     Index: {}, status: {status}",
                                    entry.index,
                                );

                                false
                            }

                            Err(err @ StorageError::ServiceError { .. }) => {
                                // This is a service error - stop consensus. Peer can be restarted when the problem is fixed.
                                return Err(err); // [port, QT-H10] `.context(..)` dropped
                            }

                            Err(err) => {
                                log::warn!(
                                    "Failed to apply collection meta operation entry with user error: {err}",
                                );

                                // This is a user error so we can safely consider it applied but with error as it was incorrect.
                                false
                            }
                        }
                    }

                    EntryType::EntryConfChangeV2 => {
                        let stop_consensus = self.apply_conf_change_entry(&entry, raw_node)?; // [port, QT-H10]

                        log::debug!(
                            "Successfully applied configuration change entry. \
                             Index: {}, stop consensus: {stop_consensus}",
                            entry.index,
                        );

                        stop_consensus
                    }

                    ty @ EntryType::EntryConfChange => {
                        return Err(err_unexpected_entry_type(ty)); // [port, QT17, QT-H10] `anyhow!(..)`
                    }
                }
            };

            if stop_consensus {
                return Ok(stop_consensus);
            }

            proof {
                // the entry's operation joined the history (or it had none)
                let (first, last) = q0.0.unwrap();
                if scoped {
                    let w = m0.wal;
                    assert(entry_ops(w, first as int, entry_index as int + 1)
                        == entry_ops(w, first as int, entry_index as int) + op_at(w, entry_index));
                    assert(spec_wal_entry(w, entry_index) == Some(entry));
                    assert(spec_wal_entry(w, entry_index) is Some);
                    assert(entry.entry_type != EntryType::EntryConfChangeV2);
                    if !(entry.data@.len() > 0 && entry.entry_type == EntryType::EntryNormal) && p3c { // [QD5c-3]
                        assert(op_at(w, entry_index) =~= Seq::<ConsensusOperations>::empty());
                        assert(entry_ops(w, first as int, entry_index as int + 1) =~= entry_ops(w, first as int, entry_index as int));
                    }
                    if entry.data@.len() > 0 && entry.entry_type == EntryType::EntryNormal {
                        let o = spec_entry_op(entry.data@).unwrap();
                        assert(self.log@@.history =~= before.log@@.history.push(self.log@@.history.last()));
                        assert(ops(self.log@@.history) =~= ops(before.log@@.history).push(o));
                    } else {
                        assert(op_at(w, entry_index) =~= Seq::<ConsensusOperations>::empty());
                    }
                    // [QD9] the agreement log gained the entry's operation, if it is still live
                    if self.agree.live@@ {
                        let a0 = pnode(m0.agree.log@).ops;
                        let e0 = entry_ops(w, first as int, entry_index as int);
                        assert(pnode(self.agree.log@).ops == pnode(before.agree.log@).ops + op_at(w, entry_index));
                        assert((a0 + e0) + op_at(w, entry_index) =~= a0 + (e0 + op_at(w, entry_index)));
                    }
                }
            }

            self.persistent.entry_applied()?; // [port, QT-H1, QT-H10] `.write()` and `.context(..)` dropped

            // [port, QT-H2] `self.applied_log.record(&entry, apply_started.elapsed())`: diagnostics, dropped
        }

        proof {
            // every queued entry was applied: the cursor passed the last one
            if q0.0 is Some && scoped {
                let (first, last) = q0.0.unwrap();
                let (cur, l) = self.persistent.apply_progress_queue.0.unwrap();
                assert(cur > last);
                if cur != last + 1 {
                    assert(entry_ops(m0.wal, first as int, cur as int) == Seq::<ConsensusOperations>::empty());
                    assert(entry_ops(m0.wal, first as int, last + 1) == Seq::<ConsensusOperations>::empty());
                }
            }
        }
        Ok(false) // do not stop consensus
    }

    /// [QD5c, R1] Configuration changes are not in QD5 (a fixed peer set). Trusted; its contract keeps the node's
    /// context, the WAL, the history and the apply queue, and nothing else.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_conf_change_entry<T: Storage>(
        &mut self, // [port, QT-H1] `&self`
        entry: &RaftEntry,
        raw_node: &mut RawNode<T>,
    ) -> (r: Result<bool, StorageError>)
        ensures
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            final(self).wal == old(self).wal,
            final(self).log == old(self).log,
            final(self).agree == old(self).agree, // [QD9]
            final(self).events@@.h0 == old(self).events@@.h0, // [QD5d] a ghost constant
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
    {
        unimplemented!("configuration changes are not in QD5 (R1)")
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_normal_entry(&mut self, entry: &RaftEntry) -> (r: Result<bool, StorageError>) // [port, QT-H1] `&self`
        ensures
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            responded_one(*old(self), *final(self), entry.data@, r), // [QD5b] P4
            old(self).node_inv() ==> final(self).node_inv(), // [QD5c] StateMatch, LogRefines, IOMatch
            final(self).wal == old(self).wal, // [QD5c]
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).log@@.view0 == old(self).log@@.view0,
            // [QD5d] the event log: it only grows; a completed application keeps the node's invariant over it
            final(self).events@@.h0 == old(self).events@@.h0,
            old(self).events@@.ev.is_prefix_of(final(self).events@@.ev),
            old(self).events_inv() && !(r is Err && r->Err_0 is ServiceError) ==> final(self).events_inv(),
            // [QD5c-3] a completed application of the entry's operation, if P3 covers it
            match spec_entry_op(entry.data@) {
                Some(o) => !(o is AddPeer || o is RemovePeer) ==> p3_one(*old(self), *final(self), o, r),
                None => true,
            },
            // [QD9] the agreement log: its coupling is kept; the flag only falls; while live, the log gained the
            // entry's operation (an entry with none, or a peer change, leaves it)
            old(self).agree_inv() ==> final(self).agree_inv(),
            agree_step(old(self).agree, final(self).agree),
            final(self).agree.live@@ ==> pnode(final(self).agree.log@).ops == pnode(old(self).agree.log@).ops + (match spec_entry_op(entry.data@) {
                Some(o) => if o is AddPeer || o is RemovePeer { Seq::<ConsensusOperations>::empty() } else { seq![o] },
                None => Seq::<ConsensusOperations>::empty(),
            }),
    {
        let ghost m0 = *self;
        proof {
            assert(pnode(m0.agree.log@).ops + Seq::<ConsensusOperations>::empty() =~= pnode(m0.agree.log@).ops);
            assert(m0.agree.log@@.is_prefix_of(m0.agree.log@@));
        }
        let operation: ConsensusOperations = operation_of_entry(entry)?; // [port, QT-H8] `entry.try_into()?`

        if matches!(
            operation,
            ConsensusOperations::AddPeer { .. } | ConsensusOperations::RemovePeer(_)
        ) {
            return Err(StorageError::service_error(
                "Peer changes must be committed as configuration entries",
            ));
        }

        let result = self.apply_with_state_machine(&operation);
        let ghost applied = *self;
        // [QD5c] the operation's segment. [SB-1] Recorded before the result is handed out: `notify_operation` requires
        // the response to be the one the history's last segment reads.
        let ghost seg = Seg { op: operation, label: reading(m0, operation, result) };
        proof {   // [A21] the history is extended by the operation's segment
            let nl = NodeLog { history: self.log@@.history.push(seg), ..self.log@@ };
            assert(self.log@@.history.is_prefix_of(nl.history)) by { assert(self.log@@.history =~= nl.history.subrange(0, self.log@@.history.len() as int)); }
            self.log.borrow_mut().update(nl, ());
        }
        proof {
            // [SR] certified before the response is handed out: with the segment just recorded, the history still
            // refines (every step it reads, after a known prefix, is a step the model takes there)
            if m0.node_inv() {
                let h0 = m0.log@@.history;
                let h1 = self.log@@.history;
                let v0 = m0.log@@.view0;
                assert(h1.drop_last() =~= h0);
                assert(h1.take(h0.len() as int) =~= h0);
                assert forall|i: int| 0 <= i < h1.len() && known(h1.take(i)) && (#[trigger] h1[i]).label is Step
                    implies qm::step(run(v0, h1.take(i)), h1[i].label->Step_0) is Some by {
                    if i < h0.len() {
                        assert(h1.take(i) =~= h0.take(i));
                        assert(h1[i] == h0[i]);
                    }
                }
                assert(log_refines(v0, h1));
            }
        }
        // [QD9] The agreement log's segment, in the send rule's order: certified as the spec's `Apply` (P3's scope
        // at the state before; the application completed, so storage's compared part moved by `p3_next`), recorded
        // with its answer, before the answer is handed out. Otherwise the log stops following storage.
        let ghost actx = m0.toc.spec_node_context();
        let ghost rec = m0.agree_inv() && m0.agree.live@@ && crate::ports::qdrant::agree::p3_scope(m0.storage(), actx, operation)
            && (result is Ok || !(result->Err_0 is ServiceError));
        proof {
            if rec {
                lemma_machine(m0.storage(), actx, operation);
                al_apply::<QM>(self.agree.log.borrow_mut(), operation, result);
                self.agree.recvd.borrow_mut().push(AMsg::<QM>::Entry { to: aidx(m0.agree), idx: pnode(m0.agree.log@).ops.len() as int, o: operation });
                self.agree.log.borrow().lemma_ok();
                assert(pnode(m0.agree.log@).ops + seq![operation] =~= pnode(m0.agree.log@).ops.push(operation));
            } else {
                self.agree.live.borrow_mut().update(false, ());
            }
        }
        self.notify_operation(&operation, clone_result(&result)); // [port, QS9] `result.clone()`
        proof { // [QD9] the coupling over the grown records
            if m0.agree_inv() {
                let n0 = pnode(m0.agree.log@);
                if rec {
                    assert(p3_one(m0, applied, operation, result));
                    assert forall|j: int| #![trigger self.responses@@[j]] 0 <= j < pnode(self.agree.log@).ops.len() implies
                        sent_rec(self.agree.log@@)[j] == reply_msg(aidx(self.agree), j, self.responses@@[j])
                        && pnode(self.agree.log@).ops[j] == self.responses@@[j].0 by {
                        if j < n0.ops.len() { assert(self.responses@@[j] == m0.responses@@[j]); }
                    }
                } else {
                    assert forall|j: int| #![trigger self.responses@@[j]] 0 <= j < pnode(self.agree.log@).ops.len() implies
                        sent_rec(self.agree.log@@)[j] == reply_msg(aidx(self.agree), j, self.responses@@[j])
                        && pnode(self.agree.log@).ops[j] == self.responses@@[j].0 by {
                        assert(self.responses@@[j] == m0.responses@@[j]);
                    }
                }
            }
        }
        // [QD5d] a completed application closes the operation's segment; after a service error it stays open (the
        // entry is applied again after a restart, and those writes belong to the same segment)
        let ghost completed = result is Ok || !(result->Err_0 is ServiceError);
        let ghost ev1 = if completed { self.events@@.ev.push(Event::Close(seg)) } else { self.events@@.ev };
        proof {   // [A21] the event log is extended by the close, if the application completed
            let el = events::EventLog { ev: ev1, ..self.events@@ };
            assert(self.events@@.ev.is_prefix_of(ev1)) by { assert(self.events@@.ev =~= ev1.subrange(0, self.events@@.ev.len() as int)); }
            self.events.borrow_mut().update(el, ());
        }
        proof {
            assert(self.storage() == applied.storage());
            assert(self.host_inv() == applied.host_inv());
            // [QD5d] growth, and LogLegal at the close
            assert(m0.events@@.ev.is_prefix_of(self.events@@.ev)) by {
                assert forall|i: int| 0 <= i < m0.events@@.ev.len() implies #[trigger] self.events@@.ev[i] == m0.events@@.ev[i] by {
                    assert(applied.events@@.ev[i] == m0.events@@.ev[i]);
                }
            }
            if m0.events_inv() && completed && events::ev_ok(self.events@@.ev) {
                let h0 = m0.events@@.h0;
                let ev0 = m0.events@@.ev;
                let ev_mid = applied.events@@.ev;
                let e = ev_mid.skip(ev0.len() as int);
                assert(ev_mid =~= ev0 + e);
                events::lemma_ev_ok_prefix(ev_mid, self.events@@.ev);
                events::lemma_ev_ok_prefix(ev0, ev_mid);
                assert(self.events@@.ev[self.events@@.ev.len() - 1] == Event::Close(seg));
                assert(!(seg.label is Unknown));
                assert(hview(applied.storage()) == events::ereplay(h0, ev_mid));
                // [QD10] the operation's ticket closes: its reading is legal between the compared parts where it
                // began (the storage before) and ended (the storage after its writes)
                assert(events::no_close(e));
                assert(events::seg_legal(events::ereplay(h0, ev0), events::ereplay(h0, ev0 + e), seg));
                events::lemma_close_seg(h0, ev0, e, seg);
                assert(self.events@@.ev =~= (ev0 + e).push(Event::Close(seg)));
            }
            if m0.node_inv() {
                let h0 = m0.log@@.history;
                let h1 = self.log@@.history;
                let v0 = m0.log@@.view0;
                assert(h1.drop_last() =~= h0);
                assert(h1.take(h0.len() as int) =~= h0);
                assert forall|i: int| 0 <= i < h1.len() && known(h1.take(i)) && (#[trigger] h1[i]).label is Step
                    implies qm::step(run(v0, h1.take(i)), h1[i].label->Step_0) is Some by {
                    if i < h0.len() {
                        assert(h1.take(i) =~= h0.take(i));
                        assert(h1[i] == h0[i]);
                    }
                }
                assert forall|i: int| 0 <= i < h1.len() implies self.responses@@[i].0 == (#[trigger] h1[i]).op
                    && reads(h1[i].label, self.responses@@[i].1) by {
                    if i < h0.len() { assert(h1[i] == h0[i]); }
                }
                if known(h1) {
                    assert forall|i: int| 0 <= i < h0.len() implies !(#[trigger] h0[i].label is Unknown) by {
                        assert(h1[i] == h0[i]);
                    }
                    assert(!(h1[h0.len() as int].label is Unknown));
                }
            }
        }
        result
    }
}

} // verus!
