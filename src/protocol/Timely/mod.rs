//! [D0] The abstract progress-tracking spec of Timely Dataflow and its safety
//! proof, ported from the Isabelle formalization (Brun, Decova, Lattuada,
//! Traytel, ITP 2021; AFP entry `Progress_Tracking`). Plan and the spec <->
//! code correspondence: docs/ghost-log/timely/roadmap.md.
pub mod zmset;
pub mod order;
pub mod finsum;
pub mod image;
pub mod graph;
pub mod propagate;
pub mod propagate_safety;
pub mod combined;
pub mod justified;
pub mod exchange;
pub mod exchange_inv;
pub mod exchange_mono;
pub mod exchange_ext;
pub mod combined_ext;
pub mod scope_out;
pub mod exchange_nl;
pub mod combined_nl;
pub mod exchange_safety;
pub mod worker; // [R7] the worker model (views, local actions)
pub mod ghost_log; // [R1, R7] the worker's ghost log, an instance of the common core
pub mod ghost_log_compose; // [R5b, R7] the composition, an instance of the library's with environment events
pub mod run; // [A18-6] the progress channels on the run theorem: FIFO per channel instead of the head premise
pub mod exec; // [A20-9] the progress channels on the run model: C1 from the calls, FIFO over the calls
