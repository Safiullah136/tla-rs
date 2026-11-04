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
    pub fn new(adds: &'a Vec<Add>, partition_columns: &'a Vec<String>, schema: ArrowSchemaRef) -> Self {
        Self { adds, partition_columns, schema }
    }

    /// The files of the container the predicate may match.
    #[verifier::external_body]
    pub fn predicate_matches(&self, predicate: Expr) -> DeltaResult<Vec<&'a Add>> {
        unimplemented!("host: DataFusion")
    }
}

} // verus!
