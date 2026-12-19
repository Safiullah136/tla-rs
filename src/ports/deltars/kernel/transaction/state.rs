//! [DL1] delta-rs `kernel/transaction/state.rs:27-31, 91`: `AddContainer`, the files a conflict check evaluates a
//! read predicate on. Trusted (DataFusion pruning); `impl Iterator` → `Vec` (T4).
use crate::ports::deltars::errors::DeltaResult;
use crate::ports::deltars::kernel::{Add, ArrowSchemaRef};
use crate::ports::deltars::shims::datafusion::logical_expr::Expr;
use vstd::prelude::*;

verus! {

pub struct AddContainer<'a> {
    pub adds: &'a Vec<Add>,
    pub partition_columns: &'a Vec<String>,
    pub schema: ArrowSchemaRef,
}

impl<'a> AddContainer<'a> {
    pub fn new(adds: &'a Vec<Add>, partition_columns: &'a Vec<String>, schema: ArrowSchemaRef) -> (r: Self)
        ensures
            r.adds == adds,
    {
        Self { adds, partition_columns, schema }
    }

    /// The files of the container the predicate may match. Contract (host, DataFusion's pruning is conservative): no file
    /// the predicate matches is left out, so an empty answer means none matches.
    #[verifier::external_body]
    pub fn predicate_matches(&self, predicate: Expr) -> (r: DeltaResult<Vec<&'a Add>>)
        ensures
            r matches Ok(v) ==> (v@.len() == 0 ==> forall|i: int| 0 <= i < self.adds@.len() ==> !crate::ports::deltars::delta_datafusion::expr_matches(predicate, #[trigger] self.adds@[i])),
    {
        unimplemented!("host: DataFusion")
    }
}

} // verus!
