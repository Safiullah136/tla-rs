//! [DL1] delta-rs `crate::delta_datafusion` (`delta_datafusion/mod.rs:138-142, 162-, 266-`): predicate parsing and
//! file matching. DataFusion is trusted as a pure function of file statistics and partition values (roadmap §2); DL2
//! states it over the spec's predicate extension. `impl Iterator` returns are `Vec`s (T4).
use crate::ports::deltars::errors::DeltaResult;
use crate::ports::deltars::kernel::{Add, LogDataHandler};
use crate::ports::deltars::shims::datafusion::logical_expr::Expr;
use crate::ports::deltars::shims::datafusion::prelude::SessionState;
use vstd::prelude::*;

verus! {

/// The expression a predicate string parses to (host: DataFusion's SQL parser, gate class 2). It depends on the
/// table schema too; the commit loop parses against snapshots whose metadata is the one at the read version (no
/// passing check lets a Metadata action through), so the schema is fixed and left implicit.
pub uninterp spec fn parse_expr(s: String) -> Expr;

pub trait DataFusionMixins {
    fn parse_predicate_expression(&self, expr: String, session: &SessionState) -> (r: DeltaResult<Expr>)
        ensures
            r matches Ok(e) ==> e == parse_expr(expr);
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
/// DataFusion's contract (gate class 2): the files matching a predicate include every file it matches.
pub proof fn axiom_matching_files(files: Seq<Add>, p: Expr)
    ensures
        forall|i: int| 0 <= i < files.len() && expr_matches(p, #[trigger] files[i]) ==>
            exists|j: int| 0 <= j < matching_files(files, seq![p]).len() && #[trigger] matching_files(files, seq![p])[j] == files[i],
{
    admit();
}

#[verifier::external_body]
pub fn files_matching_predicate<'a>(log_data: LogDataHandler<'a>, filters: &[Expr]) -> (r: DeltaResult<Vec<Add>>)
    ensures
        r matches Ok(v) ==> v@ == matching_files(crate::ports::deltars::kernel::snapshot::ldh_files(&log_data), filters@),
{
    unimplemented!("host: DataFusion")
}

} // verus!
