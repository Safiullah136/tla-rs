#!/usr/bin/env python3
"""Require Verus to reject three consumer-visible scan/cancellation mutations.

Mutants live only in TemporaryDirectory. Rejection must be a failed proof
obligation, not an import/syntax/tool error. The unchanged proof gate runs first.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def main():
    verus = sys.argv[1]
    source = Path(__file__).resolve().parents[3] / "src/ports/libp2p_kad"
    mutations = (
        ("ignore-nearer-waiting", "result_counter = None;", "result_counter = Some(0);"),
        ("lose-timeout-accounting", "self.num_waiting -= 1;", "// mutant: missing waiting decrement"),
        ("certify-cancel-as-completion", "Action::Cancel);", "Action::Complete);"),
    )
    for name, before, after in mutations:
        with tempfile.TemporaryDirectory(prefix=f"kad-{name}-") as tmp:
            root = Path(tmp)
            shutil.copytree(source, root / "libp2p_kad")
            port = root / "libp2p_kad/closest.rs"
            text = port.read_text()
            prefix, marker, body = text.partition("pub fn next(") if name == "lose-timeout-accounting" else ("", "", text)
            assert body.count(before) == 1, f"mutation site changed: {name}"
            port.write_text(prefix + marker + body.replace(before, after))
            harness = root / "verify.rs"
            harness.write_text('#![allow(dead_code, unused_imports)]\n'
                               '#![verifier::deprecated_postcondition_mut_ref_style(true)]\n'
                               'mod libp2p_kad;\nfn main() {}\n')
            result = subprocess.run([verus, str(harness), "--triggers-mode", "silent"],
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            match = re.search(r"verification results:: \d+ verified, ([1-9]\d*) errors", result.stdout)
            if result.returncode == 0 or not match or "closest.rs" not in result.stdout:
                raise AssertionError(f"{name}: expected proof rejection, got {result.returncode}\n{result.stdout}")
            if not any(message in result.stdout for message in (
                "invariant not satisfied", "precondition not satisfied", "postcondition not satisfied", "assertion failed"
            )):
                raise AssertionError(f"{name}: rejection was not a logical obligation\n{result.stdout}")
            print(f"PASS negative control {name}: Verus rejected {match[1]} proof obligation(s)")


if __name__ == "__main__":
    main()
