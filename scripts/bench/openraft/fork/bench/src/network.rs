//! [O6 bench] `benchmarks/minimal/src/network.rs` over `C`: the same in-process router (an RPC is a call into
//! the target's `Raft`), written against the v2 network trait directly (the original goes through the
//! legacy v1 adapter, a crate generic over the type configuration).
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::future::Future;
use std::sync::Arc;
use std::sync::Mutex;
use std::time::Duration;

use openraft::Config;
use openraft::EmptyNode;
use openraft::Raft;
use openraft::alias::SnapshotOf;
use openraft::alias::VoteOf;
use openraft::error::RPCError;
use openraft::error::ReplicationClosed;
use openraft::error::StreamingError;
use openraft::error::Unreachable;
use openraft::network::RPCOption;
use openraft::network::RaftNetworkFactory;
use openraft::network::v2::RaftNetworkV2;
use openraft::raft::AppendEntriesRequest;
use openraft::raft::AppendEntriesResponse;
use openraft::raft::SnapshotResponse;
use openraft::raft::VoteRequest;
use openraft::raft::VoteResponse;

use crate::store::LogStore;
use crate::store::LogStoreRef;
use crate::store::StateMachineRef;
use crate::store::NodeId;
use crate::store::StateMachineStore;
use crate::tc::C;

pub type BenchRaft = Raft<C, StateMachineRef>;

#[derive(Clone)]
pub struct Router {
    pub table: Arc<Mutex<BTreeMap<NodeId, BenchRaft>>>,
}

impl Router {
    pub fn new() -> Self {
        Router { table: Default::default() }
    }

    pub fn get_raft(&self, id: NodeId) -> BenchRaft {
        self.table.lock().unwrap().get(&id).unwrap().clone()
    }

    pub async fn new_cluster(&mut self, config: Arc<Config>, voter_ids: BTreeSet<NodeId>) -> anyhow::Result<()> {
        let mut rafts = BTreeMap::new();

        for id in voter_ids.iter() {
            let log_store = LogStoreRef(Arc::new(LogStore::default()));
            let sm = StateMachineRef(Arc::new(StateMachineStore::new()));
            let raft = Raft::new(*id, config.clone(), self.clone(), log_store, sm).await?;
            rafts.insert(*id, raft);
        }

        {
            let mut t = self.table.lock().unwrap();
            *t = rafts.clone();
        }

        rafts.get_mut(&0).unwrap().initialize(voter_ids.clone()).await?;
        let log_index = 1; // log 0: initial membership log

        for (_id, s) in rafts.iter_mut() {
            s.wait(timeout()).applied_index(Some(log_index), "init").await?;
        }

        Ok(())
    }
}

impl Default for Router {
    fn default() -> Self {
        Self::new()
    }
}

impl RaftNetworkFactory<C> for Router {
    type Network = Network;

    async fn new_client(&mut self, target: NodeId, _node: &EmptyNode) -> Self::Network {
        Network {
            target,
            target_raft: self.table.lock().unwrap().get(&target).unwrap().clone(),
        }
    }
}

pub struct Network {
    target: NodeId,
    target_raft: BenchRaft,
}

impl RaftNetworkV2<C> for Network {
    type SnapshotData = ();

    async fn append_entries(
        &mut self,
        rpc: AppendEntriesRequest<C>,
        _option: RPCOption,
    ) -> Result<AppendEntriesResponse<C>, RPCError<C>> {
        self.target_raft.append_entries(rpc).await.map_err(|e| RPCError::Unreachable(Unreachable::new(&e)))
    }

    async fn vote(&mut self, rpc: VoteRequest<C>, _option: RPCOption) -> Result<VoteResponse<C>, RPCError<C>> {
        self.target_raft.vote(rpc).await.map_err(|e| RPCError::Unreachable(Unreachable::new(&e)))
    }

    async fn full_snapshot(
        &mut self,
        vote: VoteOf<C>,
        snapshot: SnapshotOf<C, ()>,
        _cancel: impl Future<Output = ReplicationClosed> + Send + 'static,
        _option: RPCOption,
    ) -> Result<SnapshotResponse<C>, StreamingError<C>> {
        let _ = self.target;
        self.target_raft
            .install_full_snapshot(vote, snapshot)
            .await
            .map_err(|e| StreamingError::Unreachable(Unreachable::new(&e)))
    }
}

fn timeout() -> Option<Duration> {
    Some(Duration::from_millis(5_000))
}
