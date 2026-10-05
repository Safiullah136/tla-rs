//! [O1] Shim for openraft `metrics/` (port's own; TO1 slice). Metrics are host
//! code; the type config's alias module names `metrics::SerdeInstant` once
//! (`type_config.rs:248`). The struct is copied verbatim from
//! `metrics/serde_instant.rs:19-23`, without its serde / chrono / Display impls
//! (not reached by the tier).
use crate::ports::openraft::Instant;

pub struct SerdeInstant<I>
where I: Instant
{
    inner: I,
}
