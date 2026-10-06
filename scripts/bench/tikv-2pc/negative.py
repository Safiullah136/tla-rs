#!/usr/bin/env python3
"""Actual executable-guard mutations must break proof obligations, not parsing.

Each control verifies its unchanged leaf module first, then changes only the
executable guard in a temporary copy. Repository/native sources stay untouched.
These are synthetic controls, not reports of bugs in the pinned implementation.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
CONTROLS = (
    ("rollback fence", "prewrite", "if commit_ts == self.props.start_ts && (write.kind == Kind::Rollback || write.overlapped) {"),
    ("newer-version conflict", "prewrite", "if commit_ts > self.props.start_ts {"),
    ("commit minimum", "decision", "if commit_ts < lock.min_commit_ts {"),
    ("SI lock rejection", "reader", "if check_ts_conflict_si(lock,read_ts,bypass) {"),
)
ENTRY = '''#![allow(non_snake_case,unused_imports,unused_variables,dead_code)]
extern crate vstd;
#[path="model/mod.rs"] pub mod TiKV;
pub mod protocol { pub use crate::TiKV; }
#[path="port/mod.rs"] pub mod tikv;
pub mod ports { pub use crate::tikv; }
fn main() {}
'''
PROOF_FAILURE = re.compile(r"error: (?:postcondition not satisfied|precondition not satisfied|assertion failed|invariant not satisfied)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default=os.environ.get("VERUS", "verus"))
    args = parser.parse_args()
    for label, module, guard in CONTROLS:
        with tempfile.TemporaryDirectory(prefix="tikv-guard-") as temporary:
            root = Path(temporary)
            shutil.copytree(ROOT / "src/protocol/TiKV", root / "model")
            shutil.copytree(ROOT / "src/ports/tikv", root / "port")
            (root / "verify.rs").write_text(ENTRY)
            command = [args.verus, "--triggers-mode", "silent", "--rlimit", "100",
                       "--multiple-errors", "4", "--verify-only-module",
                       f"tikv::{module}", str(root / "verify.rs")]
            baseline = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if baseline.returncode:
                raise SystemExit(f"FAIL {label}: unchanged baseline did not verify\n{baseline.stdout}")
            source = root / "port" / f"{module}.rs"
            text = source.read_text()
            if text.count(guard) != 1:
                raise SystemExit(f"FAIL {label}: mutation site is not unique")
            source.write_text(text.replace(guard, "if false && " + guard.removeprefix("if "), 1))
            changed = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if changed.returncode == 0 or not PROOF_FAILURE.search(changed.stdout):
                raise SystemExit(f"FAIL {label}: expected a semantic proof rejection\n{changed.stdout}")
            print(f"PASS {label}: unchanged source verified; disabled executable guard rejected", flush=True)
    print(f"PASS {len(CONTROLS)} source guard controls; temporary copies removed")


if __name__ == "__main__":
    main()
