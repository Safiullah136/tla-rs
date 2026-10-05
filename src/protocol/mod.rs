// pub mod lock;
pub mod Jetpack; // recovery-layer single-process spec (R1 slice, Phase 51.1-51.8 + 51.13)
pub mod ChainReplication;
pub mod EPaxos;
pub mod Kademlia; // [K0] Kademlia node spec (docs/ghost-log/libp2p/roadmap.md)
pub mod LeaderElection;
pub mod PBFT;
pub mod Paxos;
pub mod PrimaryBackup;
pub mod RSL;
pub mod Raft;
pub mod Timely; // [D0] Timely progress tracking (docs/ghost-log/timely/roadmap.md)
pub mod TwoPhase;
pub mod VerticalPaxos;
pub mod common;
