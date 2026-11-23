//! [O4] The ghost log and the coupling of the openraft port to the RaftOR spec
//! (docs/ghost-log/openraft/coupling.md). Port-own and hand-written: nothing here is seeded.
//!
//!   rank   the static node set as the spec's index space (K1); the ballot encoding `enc`
//!   gstate the ghost state on `RaftState` and the ghost operations (raft-rs A3's, over `RaftState`)
//!   segment one closed segment at once (`record_segment_if`), for recordings under a ghost condition
//!   view   the state view `α`, the shadow log's agreement with the log ids, `inv`, and `ghost_init`
//!   vote   the vote path's coupling proofs (O4-2)
//!   leader the leader path's recording (O4-3)
//!   quorum `VecProgress`'s quorum soundness (O4-Q)
//!   sends  the replication streams' messages, recorded eagerly (O4-3, coupling.md §2.7)
//!   commit V2 and the commit rule (O4-3)
//!   follow the follower's side of a request (O4-4, coupling.md §2.8)
//!   purge  the purge as a view: the log ids drop a committed prefix the shadow log keeps (O4-5)
//!   snap   the follower's install and S11's stale refusal (O4-5)
//!   read   the leader's reads: the blank entry and the read request (O4-7)
//!   stream the replication stream's request builder: the commit it carries (O4-8)

pub mod rank;
pub mod gstate;
pub mod segment;
pub mod view;
pub mod vote;
pub mod leader;
pub mod quorum;
pub mod sends;
pub mod commit;
pub mod follow;
pub mod fcommit;
pub mod restart;
pub mod purge;
pub mod snap;
pub mod read;
pub mod stream;
pub mod heartbeat;   // [O10-15] IOMatch for the heartbeat workers' requests
pub mod member;   // [O8-3]
pub mod tlh; // [A21-2] the ticket history's handle: changed only by an allowed change, a rollback or a restart
pub mod tickets; // [O10-13] the ticket layer: the history with open tickets, its views and operations
pub mod ahead; // [O12] sends ahead of the certified log: the tickets the host releases while earlier ones are open
pub mod negatives; // [O12] what a ticket cannot be: the negative cases of the permission construction
pub mod keep; // [O12-3] what a restart may keep: the tickets that claim no durability
pub mod kept; // [O13-2] what a restart keeps, by position: the out positions are among the kept ones
pub mod cover; // [O12-2] coverage: a vote refusal's ticket is always one that may be marked early
pub mod grows; // [O11] the step contract's growth, chained
pub mod recv; // [A24, phase 2] the receive record's readings and IOMatch's receive half (`recv_step`)
pub mod wire; // [A24, phase 2, step 3] the physical message each record entry belongs to; one reading function for both ends
