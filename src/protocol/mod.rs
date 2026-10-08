// pub mod lock;
pub mod Jetpack; // recovery-layer single-process spec (R1 slice, Phase 51.1-51.8 + 51.13)
pub mod ChainReplication;
pub mod EPaxos;
pub mod LeaderElection;
pub mod PBFT;
pub mod Paxos;
pub mod PrimaryBackup;
pub mod RSL;
pub mod Raft;
pub mod Timely; // [D0] Timely progress tracking (docs/ghost-log/timely/roadmap.md)
pub mod TiKV; // Independent classic 2PC model; code coupling is tracked separately.
pub mod TwoPhase;
pub mod VerticalPaxos;
pub mod common;
pub mod Smoltcp; // Independent RFC 9293 model; smoltcp port coupling tracked separately.
pub mod Tcp; // [N0] Abstract RFC 9293 endpoint spec (docs/ghost-log/smoltcp/roadmap.md §3).
