//! [DL1] delta-rs `crate::delta_datafusion` (`delta_datafusion/mod.rs:138-142, 162-, 266-`): predicate parsing and
//! file matching. DataFusion is trusted as a pure function of file statistics and partition values (roadmap §2); DL2
//! states it over the spec's predicate extension. `impl Iterator` returns are `Vec`s (T4).
use crate::ports::deltars::errors::DeltaResult;
use crate::ports::deltars::kernel::{Add, LogDataHandler};
use crate::ports::deltars::shims::datafusion::logical_expr::Expr;
use crate::ports::deltars::shims::datafusion::prelude::SessionState;
use vstd::prelude::*;

verus! {

pub trait DataFusionMixins {
    fn parse_predicate_expression(&self, expr: String, session: &SessionState) -> DeltaResult<Expr>;
}

impl<'a> DataFusionMixins for LogDataHandler<'a> {
    #[verifier::external_body]
    fn parse_predicate_expression(&self, expr: String, session: &SessionState) -> DeltaResult<Expr> {
        unimplemented!("host: DataFusion")
    }
}

/// The predicate's extension: `e` matches file `a` (by its statistics and partition values; host view).
pub uninterp spec fn expr_matches(e: Expr, a: Add) -> bool;

/// The files of `files` that `filters` may match (DataFusion's pruning over statistics and partition values; host view).
pub uninterp spec fn matching_files(files: Seq<Add>, filters: Seq<Expr>) -> Seq<Add>;

/// The live files of `log_data` that `filters` may match (file statistics and partition values).
#[verifier::external_body]
pub fn files_matching_predicate<'a>(log_data: LogDataHandler<'a>, filters: &[Expr]) -> (r: DeltaResult<Vec<Add>>)
    ensures
        r matches Ok(v) ==> v@ == matching_files(crate::ports::deltars::kernel::snapshot::ldh_files(&log_data), filters@),
{
    unimplemented!("host: DataFusion")
}

} // verus!
