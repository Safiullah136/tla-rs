//! Minimal lock boundary for the original Server.
//! acquire: obtain Server::inv and recover the writer's last history snapshot.
//! release: restore Server::inv and prove that the acquired log is a prefix.
//! Readers may append only queries. vstd's standard GhostVar pair supplies the
//! history agreement; there is no custom resource algebra or protocol progress.
use std::sync::Arc;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::rwlock::{RwLock, RwLockPredicate, WriteHandle};
use crate::implementation::{Server, Mode};
use crate::model::Event;
use crate::concurrent_framework as contracts;
use crate::concurrent_rules as history_rules;

verus! {

pub struct Protected {
    pub server: Server,
    pub last: Tracked<GhostVarAuth<Seq<Event>>>,
}

pub struct LockInv {
    pub id: Loc,
}

impl Protected {
    pub open spec fn ready(&self) -> bool {
        self.server.inv() && self.server.mode == Mode::Ready
    }
}

impl RwLockPredicate<Protected> for LockInv {
    open spec fn inv(self, value: Protected) -> bool {
        &&& value.ready()
        &&& value.last@.id() == self.id
        &&& contracts::interference(value.last@@, value.server.log@, history_rules::queries())
    }
}

pub struct Shared {
    lock: Arc<RwLock<Protected, LockInv>>,
}

/// Private fields keep the acquisition snapshot attached to its actual guard.
pub struct Guard<'a> {
    handle: WriteHandle<'a, Protected, LockInv>,
    acquired: Ghost<Seq<Event>>,
}

impl Shared {
    pub closed spec fn pred(&self) -> LockInv {
        self.lock.pred()
    }

    pub fn clone(&self) -> (out: Self)
        ensures
            out.pred() == self.pred(),
    {
        Self { lock: self.lock.clone() }
    }

    pub fn new() -> (out: (Self, Tracked<GhostVar<Seq<Event>>>))
        ensures
            out.0.pred().id == out.1@.id(),
            out.1@@ == Seq::<Event>::empty(),
    {
        let server = Server::new();
        let tracked (last, receipt) = GhostVarAuth::new(Seq::<Event>::empty());
        let ghost pred = LockInv { id: last.id() };
        proof {
            contracts::interference_refl(Seq::<Event>::empty(), history_rules::queries());
        }
        let lock = RwLock::new(Protected { server, last: Tracked(last) }, Ghost(pred));
        (Self { lock: Arc::new(lock) }, Tracked(receipt))
    }

    pub fn acquire_query<'a>(&'a self) -> (out: (Protected, Guard<'a>))
        ensures
            self.pred().inv(out.0),
            out.1.for_lock(self),
            out.1.before() == out.0.server.log@,
    {
        reveal(Shared::pred);
        reveal(Guard::before);
        let (value, handle) = self.lock.acquire_write();
        let ghost acquired = value.server.log@;
        (value, Guard { handle, acquired: Ghost(acquired) })
    }

    pub fn acquire_writer<'a>(&'a self, Tracked(last): Tracked<&GhostVar<Seq<Event>>>) -> (out: (
        Protected,
        Guard<'a>,
    ))
        requires
            last.id() == self.pred().id,
        ensures
            self.pred().inv(out.0),
            out.1.for_lock(self),
            out.1.before() == out.0.server.log@,
            contracts::interference(last@, out.0.server.log@, history_rules::queries()),
    {
        let (value, guard) = self.acquire_query();
        proof {
            value.last.borrow().agree(last);
        }
        (value, guard)
    }
}

impl<'a> Guard<'a> {
    pub closed spec fn before(&self) -> Seq<Event> {
        self.acquired@
    }

    pub closed spec fn for_lock(&self, shared: &Shared) -> bool {
        self.handle.rwlock() == *shared.lock
    }

    pub open spec fn release_pre(&self, shared: &Shared, value: Protected) -> bool {
        &&& self.for_lock(shared)
        &&& shared.pred().inv(value)
        &&& contracts::extends(self.before(), value.server.log@)
    }

    /// One fixed release contract for every thread.
    pub fn release(self, shared: &Shared, value: Protected)
        requires
            self.release_pre(shared, value),
    {
        reveal(Shared::pred);
        reveal(Guard::for_lock);
        self.handle.release_write(value);
    }
}

} // verus!
