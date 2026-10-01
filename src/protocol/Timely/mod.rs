//! [D0] The abstract progress-tracking spec of Timely Dataflow and its safety
//! proof, ported from the Isabelle formalization (Brun, Decova, Lattuada,
//! Traytel, ITP 2021; AFP entry `Progress_Tracking`). Plan and the spec <->
//! code correspondence: docs/ghost-log/timely/roadmap.md.
pub mod zmset;
pub mod order;
pub mod justified;
pub mod exchange;
pub mod exchange_inv;
pub mod exchange_safety;
