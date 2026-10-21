//! TiKV `src/storage/txn/flow_controller`, the type the scheduler's struct names (T9-subset, [T2-3]): the write
//! flow controller. Flow control is the host's (the scheduler's `handle_flow_control` is not carried); the methods
//! the carried code could reach answer "not throttled".
pub struct FlowController;
impl FlowController {
    pub fn should_drop(&self, _region_id: u64) -> bool { false }
    pub fn enabled(&self) -> bool { false }
    pub fn unconsume(&self, _region_id: u64, _bytes: usize) {}
}
