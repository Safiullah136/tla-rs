//! [O4-3] The leader path's recording: the leader appends a batch of entries, one `LClientRequest` per entry.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::LClientRequest;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::PayloadOf;

verus! {

/// The spec value of an entry's payload (an uninterpreted view: the spec compares values, never reads them; a
/// membership payload reads as a value with no configuration change, the static gate).
pub uninterp spec fn payload_value(p: PayloadOf) -> int;

/// The spec entries of a leader's batch at spec term `t`.
pub open spec fn batch_entries(t: int, payloads: Seq<PayloadOf>) -> Seq<LLogEntry> {
    payloads.map_values(|p: PayloadOf| LLogEntry { term: t, value: payload_value(p), change: LConfChange::NoChange })
}

/// The writes of the `k`-th client request on the log `base`: the log grown by the entry, the accepted prefix to it.
pub open spec fn cr_sets(base: Seq<LLogEntry>, es: Seq<LLogEntry>, k: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::RaftLog, LogValue::VLog(base + es.take(k + 1))),
        (LogField::Accepted, LogValue::VInt(base.len() + k + 1)),
    ]
}

/// The ghost log after the client requests of `es`, one closed segment each.
pub open spec fn cr_log(l: Seq<Entry>, base: Seq<LLogEntry>, es: Seq<LLogEntry>) -> Seq<Entry>
    decreases es.len(),
{
    if es.len() == 0 { l } else {
        segment(cr_log(l, base, es.drop_last()), Entry::Tick, cr_sets(base, es, es.len() - 1), Seq::<(int, LRaftMessage)>::empty(),
            ActionLabel::ClientRequest { value: es.last().value })
    }
}

/// The state after the client requests.
pub open spec fn cr_post(s: LState, es: Seq<LLogEntry>) -> LState {
    if es.len() == 0 { s } else { LState { log: s.log + es, accepted: (s.log.len() + es.len()) as int, ..s } }
}

pub proof fn lemma_cr_sets(s: LState, base: Seq<LLogEntry>, es: Seq<LLogEntry>, k: int)
    ensures apply_sets(s, cr_sets(base, es, k)) == (LState { log: base + es.take(k + 1), accepted: base.len() + k + 1, ..s }),
{
    let q = cr_sets(base, es, k);
    assert(q.take(2) =~= q);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
}

/// The client requests keep the log layer's invariant and replay to the grown log.
pub proof fn lemma_client_requests(l: Seq<Entry>, es: Seq<LLogEntry>, c: LConstants)
    requires
        crate::protocol::RaftOR::ghost_log::log_inv(l, c),
        crate::protocol::RaftOR::ghost_log::wf(l),
        crate::protocol::RaftOR::ghost_log::routed(l),
        fully_closed(l),
        replay(l).role is Leader,
        forall|k: int| #![trigger es[k]] 0 <= k < es.len() ==> es[k].term == replay(l).current_term && es[k].change is NoChange,
    ensures
        crate::protocol::RaftOR::ghost_log::log_inv(cr_log(l, replay(l).log, es), c),
        crate::protocol::RaftOR::ghost_log::wf(cr_log(l, replay(l).log, es)),
        crate::protocol::RaftOR::ghost_log::routed(cr_log(l, replay(l).log, es)),
        fully_closed(cr_log(l, replay(l).log, es)),
        replay(cr_log(l, replay(l).log, es)) == cr_post(replay(l), es),
        l.is_prefix_of(cr_log(l, replay(l).log, es)),
    decreases es.len(),
{
    let base = replay(l).log;
    if es.len() == 0 {
        lemma_prefix_refl(l);
    } else {
        let d = es.drop_last();
        assert forall|k: int| #![trigger d[k]] 0 <= k < d.len() implies d[k].term == replay(l).current_term && d[k].change is NoChange by {
            assert(d[k] == es[k]);
        }
        lemma_client_requests(l, d, c);
        let lp = cr_log(l, base, d);
        let sp = replay(lp);
        let k = es.len() - 1;
        let sets = cr_sets(base, es, k);
        let label = ActionLabel::ClientRequest { value: es.last().value };
        lemma_cr_sets(sp, base, es, k);
        lemma_apply_sets_empty(sp);
        assert(base + es.take(k + 1) =~= (base + d).push(es.last()));
        assert(d.len() == 0 ==> base + d =~= base);
        assert(sp.log == base + d);
        assert(es.last() == (LLogEntry { term: sp.current_term, value: es.last().value, change: LConfChange::NoChange }));
        assert(LClientRequest(sp, apply_sets(sp, sets), c, es.last().value, send_msgs(Seq::<(int, LRaftMessage)>::empty())));
        assert(segment_ok(sp, c, Entry::Tick, sets, Seq::<(int, LRaftMessage)>::empty(), label));
        lemma_segment(lp, Entry::Tick, sets, Seq::<(int, LRaftMessage)>::empty(), label, c);
        lemma_prefix_trans(l, lp, cr_log(l, base, es));
        assert(base + es =~= base + es.take(k + 1));
    }
}

impl RaftState {
    /// [O4-3] The leader's batch: one `LClientRequest` per entry, and the shadow log grown by the entries.
    pub fn record_client_requests(&mut self, Ghost(es): Ghost<Seq<LLogEntry>>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            replay(old(self).glog()).role is Leader,
            forall|k: int| #![trigger es[k]] 0 <= k < es.len() ==> es[k].term == replay(old(self).glog()).current_term && es[k].change is NoChange,
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            replay(self.glog()) == cr_post(replay(old(self).glog()), es),
            old(self).glog().is_prefix_of(self.glog()),
            *self == (RaftState { gs: GhostState {
                log: self.gs.log,
                log_g: Ghost(old(self).gs.log_g@ + es),
                accepted_g: Ghost(if es.len() == 0 { old(self).gs.accepted_g@ } else { (old(self).gs.log_g@.len() + es.len()) as int }),
                ..old(self).gs }, ..*old(self) }),
    {
        let ghost l = self.gs.log@;
        proof { lemma_client_requests(l, es, self.gc()); }
        self.gs.log = Ghost(cr_log(l, replay(l).log, es));
        self.gs.log_g = Ghost(self.gs.log_g@ + es);
        self.gs.accepted_g = Ghost(if es.len() == 0 { self.gs.accepted_g@ } else { self.gs.log_g@.len() as int });
    }
}

} // verus!
