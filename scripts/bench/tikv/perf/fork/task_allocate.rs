
// [TiKV perf fork, sched] TiKV's `Task::allocate` and its test, verbatim (v8.5.8 src/storage/txn/task.rs): the port
// carries the task as the scheduler sees it and leaves the memory quota to the host (task.rs, "Not carried");
// TiKV's `run_cmd` (the glue) allocates its tasks with it.
impl Task {
    pub(super) fn allocate(
        cid: u64,
        cmd: Command,
        memory_quota: Arc<MemoryQuota>,
    ) -> Result<Self, tikv_util::memory::MemoryQuotaExceeded> {
        let tracker_token = get_tls_tracker_token();
        let cmd_size = cmd.approximate_heap_size();
        let mut task = Task {
            cid,
            tracker_token,
            cmd: Some(cmd),
            extra_op: ExtraOp::Noop,
            owned_quota: None,
        };
        let mut quota = OwnedAllocated::new(memory_quota);
        quota.alloc(cmd_size)?;
        SCHED_TXN_MEMORY_QUOTA
            .in_use
            .set(quota.source().in_use() as i64);
        task.owned_quota = Some(quota);

        Ok(task)
    }
}

#[cfg(test)]
mod tests {
    use kvproto::kvrpcpb::PrewriteRequest;

    use super::*;
    use crate::storage::TypedCommand;

    #[test]
    fn test_alloc_memory_quota() {
        let p = PrewriteRequest::default();
        let cmd: TypedCommand<_> = p.into();
        let quota = Arc::new(MemoryQuota::new(1 << 32));
        let task = Task::allocate(0, cmd.cmd, quota.clone()).unwrap();
        assert_ne!(quota.in_use(), 0);
        drop(task);
        assert_eq!(quota.in_use(), 0);
    }
}
