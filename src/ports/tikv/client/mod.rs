//! [C] The client side (docs/ghost-log/tikv/client-model.md): TiDB's and client-go's decision procedures
//! translated into spec functions, the hosts' premises as their obligation.
pub mod gc_safe_point; // [C-1] the GC safe point: the reports, the worker's computation, the lease, the commit path's checks
pub mod lock_resolver; // [C-2] the lock resolver: the resolved-status cache, the resolve closure, the async route, the GC worker's batch
