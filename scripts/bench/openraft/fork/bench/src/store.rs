//! [O6 bench] `benchmarks/minimal/src/store.rs` over `C`: the same in-memory log store and the same empty
//! state machine; the snapshot data is `()` (the port's type configuration fixes it) and the v1 snapshot
//! receiver is gone (the network is v2).
use std::collections::BTreeMap;
use std::fmt::Debug;
use std::io;
use std::ops::RangeBounds;
use std::sync::Arc;

use futures::Stream;
use openraft::EntryPayload;
use openraft::OptionalSend;
use openraft::alias::EntryOf;
use openraft::alias::LogIdOf;
use openraft::alias::SnapshotMetaOf;
use openraft::alias::SnapshotOf;
use openraft::alias::StoredMembershipOf;
use openraft::alias::VoteOf;
use openraft::entry::RaftEntry;
use openraft::storage::EntryResponder;
use openraft::storage::IOFlushed;
use openraft::storage::LogState;
use openraft::storage::RaftLogReader;
use openraft::storage::RaftLogStorage;
use openraft::storage::RaftSnapshotBuilder;
use openraft::storage::RaftStateMachine;
use tokio::sync::RwLock;

use crate::tc::C;

pub type NodeId = u64;

#[derive(Debug)]
pub struct StoredSnapshot {
    pub meta: SnapshotMetaOf<C>,
}

#[derive(Debug, Default, Clone)]
pub struct StateMachine {
    pub last_applied_log: Option<LogIdOf<C>>,
    pub last_membership: StoredMembershipOf<C>,
}

/// The stores, behind local handles: the fork's storage traits take no type parameter, so an impl for
/// `Arc<_>` (a foreign type) is not allowed there; both builds use the same handles.
#[derive(Clone, Default)]
pub struct LogStoreRef(pub Arc<LogStore>);

#[derive(Clone, Default)]
pub struct StateMachineRef(pub Arc<StateMachineStore>);

impl std::ops::Deref for LogStoreRef {
    type Target = LogStore;
    fn deref(&self) -> &LogStore {
        &self.0
    }
}

impl std::ops::Deref for StateMachineRef {
    type Target = StateMachineStore;
    fn deref(&self) -> &StateMachineStore {
        &self.0
    }
}

pub struct LogStore {
    vote: RwLock<Option<VoteOf<C>>>,
    log: RwLock<BTreeMap<u64, EntryOf<C>>>,
    last_purged_log_id: RwLock<Option<LogIdOf<C>>>,
}

impl LogStore {
    pub fn new() -> Self {
        Self {
            vote: RwLock::new(None),
            log: RwLock::new(BTreeMap::new()),
            last_purged_log_id: RwLock::new(None),
        }
    }
}

impl Default for LogStore {
    fn default() -> Self {
        Self::new()
    }
}

pub struct StateMachineStore {
    sm: RwLock<StateMachine>,
    current_snapshot: RwLock<Option<StoredSnapshot>>,
}

impl StateMachineStore {
    pub fn new() -> Self {
        Self {
            sm: RwLock::new(StateMachine::default()),
            current_snapshot: RwLock::new(None),
        }
    }
}

impl Default for StateMachineStore {
    fn default() -> Self {
        Self::new()
    }
}

impl RaftLogReader<C> for LogStoreRef {
    async fn try_get_log_entries<RB: RangeBounds<u64> + Clone + Debug + OptionalSend>(
        &mut self,
        range: RB,
    ) -> Result<Vec<EntryOf<C>>, io::Error> {
        let mut entries = vec![];
        {
            let log = self.log.read().await;
            for (_, ent) in log.range(range.clone()) {
                entries.push(ent.clone());
            }
        };
        Ok(entries)
    }

    async fn read_vote(&mut self) -> Result<Option<VoteOf<C>>, io::Error> {
        Ok(*self.vote.read().await)
    }
}

impl RaftSnapshotBuilder<C> for StateMachineRef {
    type SnapshotData = ();

    async fn build_snapshot(&mut self) -> Result<SnapshotOf<C, ()>, io::Error> {
        let (last_applied_log, last_membership) = {
            let sm = self.sm.read().await;
            (sm.last_applied_log, sm.last_membership.clone())
        };
        let meta = SnapshotMetaOf::<C> {
            last_log_id: last_applied_log,
            last_membership,
        };
        {
            let mut current_snapshot = self.current_snapshot.write().await;
            *current_snapshot = Some(StoredSnapshot { meta: meta.clone() });
        }
        Ok(SnapshotOf::<C, ()> { meta, snapshot: () })
    }
}

impl RaftLogStorage<C> for LogStoreRef {
    async fn get_log_state(&mut self) -> Result<LogState<C>, io::Error> {
        let log = self.log.read().await;
        let last = log.iter().next_back().map(|(_, ent)| ent.log_id());
        let last_purged = *self.last_purged_log_id.read().await;
        let last = last.or(last_purged);
        Ok(LogState {
            last_purged_log_id: last_purged,
            last_log_id: last,
        })
    }

    async fn save_vote(&mut self, vote: &VoteOf<C>) -> Result<(), io::Error> {
        let mut v = self.vote.write().await;
        *v = Some(*vote);
        Ok(())
    }

    async fn truncate_after(&mut self, last_log_id: Option<LogIdOf<C>>) -> Result<(), io::Error> {
        let start_index = match last_log_id {
            Some(log_id) => log_id.index() + 1,
            None => 0,
        };
        let mut log = self.log.write().await;
        log.split_off(&start_index);
        Ok(())
    }

    async fn purge(&mut self, log_id: LogIdOf<C>) -> Result<(), io::Error> {
        {
            let mut p = self.last_purged_log_id.write().await;
            *p = Some(log_id);
        }
        let mut log = self.log.write().await;
        *log = log.split_off(&(log_id.index() + 1));
        Ok(())
    }

    async fn append<I>(&mut self, entries: I, callback: IOFlushed<C>) -> Result<(), io::Error>
    where I: IntoIterator<Item = EntryOf<C>> + Send {
        {
            let mut log = self.log.write().await;
            log.extend(entries.into_iter().map(|entry| (entry.index(), entry)));
        }
        callback.io_completed(Ok(()));
        Ok(())
    }

    type LogReader = Self;

    async fn get_log_reader(&mut self) -> Self::LogReader {
        self.clone()
    }
}

impl RaftStateMachine<C> for StateMachineRef {
    type SnapshotData = ();

    async fn applied_state(&mut self) -> Result<(Option<LogIdOf<C>>, StoredMembershipOf<C>), io::Error> {
        let sm = self.sm.read().await;
        Ok((sm.last_applied_log, sm.last_membership.clone()))
    }

    async fn apply<Strm>(&mut self, mut entries: Strm) -> Result<(), io::Error>
    where Strm: Stream<Item = Result<EntryResponder<C>, io::Error>> + Unpin + OptionalSend {
        use futures::TryStreamExt;

        let mut sm = self.sm.write().await;

        while let Some((entry, responder)) = entries.try_next().await? {
            sm.last_applied_log = Some(entry.log_id);

            match entry.payload {
                EntryPayload::Blank | EntryPayload::Normal(_) => {}
                EntryPayload::Membership(ref mem) => {
                    sm.last_membership = StoredMembershipOf::<C>::new(Some(entry.log_id), mem.clone());
                }
            };

            if let Some(responder) = responder {
                responder.send(());
            }
        }
        Ok(())
    }

    async fn install_snapshot(&mut self, meta: &SnapshotMetaOf<C>, _snapshot: ()) -> Result<(), io::Error> {
        {
            let mut sm = self.sm.write().await;
            sm.last_applied_log = meta.last_log_id;
            sm.last_membership = meta.last_membership.clone();
        }
        let mut current_snapshot = self.current_snapshot.write().await;
        *current_snapshot = Some(StoredSnapshot { meta: meta.clone() });
        Ok(())
    }

    async fn get_current_snapshot(&mut self) -> Result<Option<SnapshotOf<C, ()>>, io::Error> {
        match &*self.current_snapshot.read().await {
            Some(snapshot) => Ok(Some(SnapshotOf::<C, ()> {
                meta: snapshot.meta.clone(),
                snapshot: (),
            })),
            None => Ok(None),
        }
    }

    type SnapshotBuilder = Self;

    async fn get_snapshot_builder(&mut self) -> Self::SnapshotBuilder {
        self.clone()
    }
}
