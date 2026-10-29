//! [N0] The abstract TCP endpoint spec, its two-endpoint model and their safety proofs
//! (docs/ghost-log/smoltcp/roadmap.md §3). Written from RFC 9293 before any port of smoltcp's code
//! (roadmap §6); no clause is taken from an implementation or from the first cut on `work/smoltcp`.
pub mod types;
pub mod endpoint;
pub mod robust;
pub mod dist;
pub mod stream;
pub mod ghost_log;
pub mod glog; // [N10-1] the endpoint log on the shared core
pub mod glog_compose; // [N10-4] the composition on the shared library
pub mod view;
pub mod compose;
