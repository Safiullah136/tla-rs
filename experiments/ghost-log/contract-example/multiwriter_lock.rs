//! One acquire/release contract for every writer and query.
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::{Loc, iset::GhostISetAuth};
use vstd::rwlock::{RwLock, RwLockPredicate, WriteHandle};
use crate::implementation::{Server, Mode};
use crate::model::Event;
use crate::history_resource::{HistoryAuth, Prefix};
use crate::entry_credits::Credits;
use crate::concurrent_framework::extends;
use crate::multiwriter_rules::indices;

verus! {

pub struct Protected {
    pub server: Server,
    pub history: Tracked<HistoryAuth<Event>>,
    pub used: Tracked<Credits>,
    pub ranges: Tracked<GhostISetAuth<int>>,
}

pub struct LockInv {
    pub id: Loc,
    pub credits: Loc,
    pub ranges: Loc,
}

impl LockInv {
    pub open spec fn state_inv(self, p: Protected) -> bool {
        &&& p.server.inv() && p.server.mode == Mode::Ready
        &&& p.history@.id() == self.id
        &&& p.used@.id() == self.credits
        &&& p.used@@ == p.server.logical().entries.len()
        &&& p.ranges@.id() == self.ranges
        &&& p.ranges@@ == indices(0, p.server.logical().entries.len())
    }
}

impl RwLockPredicate<Protected> for LockInv {
    open spec fn inv(self, p: Protected) -> bool {
        self.state_inv(p) && p.history@@ == p.server.log@
    }
}

pub struct Shared {
    lock: Arc<RwLock<Protected, LockInv>>,
}

pub struct Guard<'a> {
    handle: WriteHandle<'a, Protected, LockInv>,
    acquired: Ghost<Seq<Event>>,
}

impl Shared {
    pub closed spec fn pred(self) -> LockInv {
        self.lock.pred()
    }

    pub fn new() -> (out: (Self, Tracked<Credits>))
        ensures
            out.1@.id() == out.0.pred().credits,
            out.1@@ == usize::MAX,
    {
        let server = Server::new();
        let tracked history = HistoryAuth::new(Seq::empty());
        let tracked mut credits = Credits::new();
        let tracked used = credits.split(0);
        let tracked (ranges, empty) = GhostISetAuth::new(indices(0, 0));
        let ghost pred = LockInv { id: history.id(), credits: used.id(), ranges: ranges.id() };
        let lock = RwLock::new(
            Protected {
                server,
                history: Tracked(history),
                used: Tracked(used),
                ranges: Tracked(ranges),
            },
            Ghost(pred),
        );
        (Self { lock: Arc::new(lock) }, Tracked(credits))
    }

    pub fn clone(&self) -> (out: Self)
        ensures
            out.pred() == self.pred(),
    {
        Self { lock: self.lock.clone() }
    }

    pub fn acquire<'a>(&'a self) -> (out: (Protected, Guard<'a>))
        ensures
            self.pred().inv(out.0),
            out.1.for_lock(self),
            out.1.before() == out.0.server.log@,
    {
        reveal(Shared::pred);
        reveal(Guard::before);
        let (p, handle) = self.lock.acquire_write();
        let ghost h = p.server.log@;
        (p, Guard { handle, acquired: Ghost(h) })
    }
}

impl<'a> Guard<'a> {
    pub closed spec fn before(self) -> Seq<Event> {
        self.acquired@
    }

    pub closed spec fn for_lock(self, s: &Shared) -> bool {
        self.handle.rwlock() == *s.lock
    }

    pub open spec fn release_pre(self, s: &Shared, p: Protected) -> bool {
        self.for_lock(s) && s.pred().state_inv(p) && p.history@@ == self.before() && extends(
            self.before(),
            p.server.log@,
        )
    }

    pub fn release(self, s: &Shared, mut p: Protected) -> (out: Tracked<Prefix<Event>>)
        requires
            self.release_pre(s, p),
        ensures
            out@.id() == s.pred().id,
            out@@ == p.server.log@,
    {
        reveal(Shared::pred);
        reveal(Guard::for_lock);
        let tracked receipt;
        proof {
            p.history.borrow_mut().advance(p.server.log@);
            receipt = p.history.borrow().snapshot();
        }
        self.handle.release_write(p);
        Tracked(receipt)
    }
}

} // verus!
