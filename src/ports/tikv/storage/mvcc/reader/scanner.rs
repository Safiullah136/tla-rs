//! TiKV `src/storage/mvcc/reader/scanner/mod.rs`, the one function the prewrite command calls (T9-subset,
//! verbatim): whether a key range holds data (the `skip_constraint_check` guard of a prewrite). The scanners
//! themselves (range scans: `forward`, `backward`) are outside the gate and not carried.
use vstd::prelude::*;
use crate::ports::tikv::surface::codec::lex_lt;
use crate::ports::tikv::surface::views::cf_of;
use crate::ports::tikv::shims::engine_traits::CfName;
use crate::ports::tikv::txn_types::Key;

use crate::ports::tikv::storage::{
    kv::{CfStatistics, CursorBuilder, ScanMode, Snapshot},
    mvcc::Result,
};

verus! { // [port, T-slice]

/// [port, T-slice] Whether the column family holds a key in `[left, right)`: a seek on a bounded cursor. Trusted
/// at the signature (the cursor contract would prove it: a seek to `left` within `..right` lands on a key of
/// the range or on none); the engine may also report `true` early (too many internal keys skipped), which the
/// contract allows.
#[verifier::external_body]
pub fn has_data_in_range<S: Snapshot>(
    snapshot: S,
    cf: CfName,
    left: &Key,
    right: &Key,
    statistic: &mut CfStatistics,
) -> (r: Result<bool>)
    ensures
        r is Ok && !r.unwrap() ==> forall|p: Seq<u8>| #[trigger] cf_of(snapshot.mvcc_view(), cf).dom().contains(p) ==>
            lex_lt(p, left.0@) || !lex_lt(p, right.0@),
{
    let mut cursor = CursorBuilder::new(&snapshot, cf)
        .range(None, Some(right.clone()))
        .scan_mode(ScanMode::Forward)
        .fill_cache(true)
        .max_skippable_internal_keys(100)
        .build()?;
    match cursor.seek(left, statistic) {
        Ok(valid) => {
            if valid && cursor.key(statistic) < right.as_encoded().as_slice() {
                return Ok(true);
            }
        }
        Err(e)
            if e.to_string()
                .contains("Result incomplete: Too many internal keys skipped") =>
        {
            return Ok(true);
        }
        err @ Err(_) => {
            err?;
        }
    }
    Ok(false)
}

} // verus!
