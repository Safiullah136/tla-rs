//! The Percolator transaction spec and its safety proof: work/tikv-2pc's classic 2PC model, extended (model.rs's header).
//! The ghost-log instance and the composition follow; src/ports/tikv refines it (docs/ghost-log/tikv/roadmap.md).
pub mod model;
pub mod safety;
pub mod msgs; // [DS-M] the messages: requests, replies, what they say, the request a store's action answers
pub mod ghost_log; // [T0] the node log: projections, evidence labels, the local certificate (roadmap §3.1–§3.4)
pub mod compose; // [T0] the composition: stores + the environment node, the composed state, the lift of local certificates (roadmap §3.1, §3.4)
pub mod t0_instance; // [T0] the pure-spec composition instance: two out-of-order Begins and one Prewrite (roadmap §5, T0's acceptance)
pub mod compose_ext; // [T-slice] extending a composed run one segment at a time (acceptance point 1)
pub mod t3a_instance; // [T3a] a positive witness: one behaviour through PrewriteAsync / DecideAsync / FenceSecondary
pub mod run; // [TIO-5] the run theorem's spec-level core: the facts evidence claims, kept by the spec's steps
pub mod gc_instance; // [GC-2] a positive witness: one behaviour through AdvanceSafePoint / GcVersion / GcNeutral / GcDelete / GcFence
pub mod dist_spec; // [DS] the distributed specification in one place: node state, node action, the system's step; it refines model.rs (docs/ghost-log/tikv/dist-spec.md)
pub mod msg_locks; // [DS-M5] what the prewrite replies and the issued commit timestamps say, in the form that stays true
pub mod msg_spec; // [DS-M1] the distributed specification with messages: requests and replies carry the evidence; it refines dist_spec.rs
pub mod msg_logs; // [DS-M6c] certified logs under an admitted schedule are a behaviour of msg_spec.rs (first slice)
pub mod msg_stamp; // [DS-W1] the run theorem's core on msg_spec.rs, for every store action
