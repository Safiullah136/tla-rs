//! TiKV `src/server`, the one item the ported lock-manager interface names (T9-subset): the wait-for-entries
//! callback of the deadlock detector's waiter manager.
pub mod lock_manager {
    pub mod waiter_manager {
        use crate::ports::tikv::shims::kvproto::deadlock::WaitForEntry;
        pub type Callback = Box<dyn FnOnce(Vec<WaitForEntry>) + Send>;
    }
}
