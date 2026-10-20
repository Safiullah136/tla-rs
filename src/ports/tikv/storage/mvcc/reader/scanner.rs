//! TiKV `src/storage/mvcc/reader/scanner/mod.rs`, the one function the prewrite command calls (T9-subset,
//! verbatim): whether a key range holds data (the `skip_constraint_check` guard of a prewrite). The scanners
//! themselves (range scans: `forward`, `backward`) are outside the gate and not carried.
use crate::ports::tikv::shims::engine_traits::CfName;
use crate::ports::tikv::txn_types::Key;

use crate::ports::tikv::storage::{
    kv::{CfStatistics, CursorBuilder, ScanMode, Snapshot},
    mvcc::Result,
};

pub fn has_data_in_range<S: Snapshot>(
    snapshot: S,
    cf: CfName,
    left: &Key,
    right: &Key,
    statistic: &mut CfStatistics,
) -> Result<bool> {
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
