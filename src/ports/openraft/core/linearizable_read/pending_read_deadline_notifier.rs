//! [O1b] Shim for openraft `core/linearizable_read/pending_read_deadline_notifier.rs`
//! (port's own; T1, host plumbing). The original spawns a task that watches the
//! earliest pending-read deadline and sends `Notification::PendingReadDeadlineReached`
//! to the core when it passes; the lifted decisions only call `set_deadline`.
//! Here the deadline is recorded; delivering the notification at that time is
//! the host's job (the timer side of boundary row K6).
use std::cell::Cell;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::type_config::alias::InstantOf;

pub(crate) struct PendingReadDeadlineNotifier<C>
where C: RaftTypeConfig
{
    deadline: Cell<Option<InstantOf<C>>>,
}

impl<C> PendingReadDeadlineNotifier<C>
where C: RaftTypeConfig
{
    pub(crate) fn new() -> Self {
        Self { deadline: Cell::new(None) }
    }

    pub(crate) fn set_deadline(&self, deadline: Option<InstantOf<C>>) {
        self.deadline.set(deadline);
    }

    pub(crate) fn deadline(&self) -> Option<InstantOf<C>> {
        self.deadline.get()
    }
}
