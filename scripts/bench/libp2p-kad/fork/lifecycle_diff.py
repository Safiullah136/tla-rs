#!/usr/bin/env python3
"""[K5] The first cut's lifecycle differential (lifecycle.py's trace generators) between the witness crate built from
the original kad crate (target/integration) and from the fork's, the verified port (target/integration-port, made by
integration/prepare.py --fork): closest, fixed, disjoint, bucket, geometry and expiry traces, each against the
original (not the corrected source, which the first cut used for the last four). Usage: lifecycle_diff.py, after
`prepare.py --fork DIR` and a `cargo build` in target/integration-port (prepare.py does not build)."""
import os
from pathlib import Path
import subprocess
import sys

B = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(B))
import lifecycle  # noqa: E402

exe = "target/debug/kad-integration-witness"
upstream = str(B / "target/integration" / exe)
port = str(B / "target/integration-port" / exe)
env = dict(os.environ)
env["KAD_DISTANCES"] = subprocess.check_output([upstream, "--distances"], text=True).strip()
for mode, cases in [("--closest-traces", lifecycle.closest_cases()), ("--fixed-traces", lifecycle.fixed_cases()),
                    ("--disjoint-traces", lifecycle.disjoint_cases()), ("--routing-traces", lifecycle.bucket_cases()),
                    ("--routing-geometry-traces", lifecycle.geometry_cases()), ("--expiry", lifecycle.expiry_cases())]:
    lifecycle.compare(port, upstream, mode, cases, env)
