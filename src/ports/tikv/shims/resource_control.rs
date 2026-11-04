//! Shim for `resource_control` (T9-import, [T2-3]): the resource-group manager and controller the scheduler's
//! struct names (never constructed here) and the task metadata the pool's `spawn` takes (an opaque label).
use crate::ports::tikv::shims::kvproto::kvrpcpb::ResourceControlContext;
pub struct ResourceController;
pub struct ResourceGroupManager;
#[derive(Clone, Default)]
pub struct TaskMetadata<'a>(std::marker::PhantomData<&'a ()>);
impl<'a> TaskMetadata<'a> {
    /// (upstream copies what it reads of the context: the result borrows nothing)
    pub fn from_ctx(_ctx: &ResourceControlContext) -> Self { TaskMetadata(std::marker::PhantomData) }
}
