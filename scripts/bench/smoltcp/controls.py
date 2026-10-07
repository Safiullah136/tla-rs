#!/usr/bin/env python3
"""Check that the four native counterexamples cannot prove RFC refinement.

Each control reverses exactly one verified counterexample postcondition in a
throwaway proof module. No implementation or upstream source is modified.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CASES = ("rejects_synchronized_syn", "rejects_nonexact_rst", "rejects_unsent_ack", "rejects_post_fin_text")


def run(verus, root, function=None):
    args = [verus, "--no-cheating", "--triggers-mode", "silent", "-V", "spinoff-all",
            "--verify-only-module", "coupling"]
    if function:
        args += ["--verify-function", function]
    result = subprocess.run(args + [str(root)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return result.returncode, result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default=os.environ.get("VERUS", "verus"))
    args = parser.parse_args()
    status, output = run(args.verus, HERE / "refinement.rs")
    if status:
        raise RuntimeError("counterexample baseline failed:\n" + output)
    print("baseline: physical I/O coupling and all four counterexample guards verify")
    original = (ROOT / "src/ports/smoltcp/coupling.rs").read_text()
    with tempfile.TemporaryDirectory(prefix="smoltcp-controls-") as directory:
        work = Path(directory)
        for case in CASES:
            begin = original.index("pub fn " + case + "(")
            post = original.index("ensures !process_refines", begin)
            next_fn = original.find("pub fn ", begin + 1)
            if next_fn >= 0 and post >= next_fn:
                raise RuntimeError("control postcondition not inside " + case)
            mutant = original[:post] + original[post:].replace("ensures !process_refines",
                                                              "ensures process_refines", 1)
            module = work / (case + ".rs")
            module.write_text(mutant)
            root = work / "root.rs"
            root.write_text(
                '#![allow(non_snake_case, unused_imports, unused_variables, dead_code)]\n'
                'extern crate vstd;\n'
                f'#[path = "{ROOT / "src/protocol/Smoltcp/mod.rs"}"] pub mod Smoltcp;\n'
                'pub mod protocol { pub use crate::Smoltcp; }\n'
                f'#[path = "{ROOT / "src/ports/smoltcp/mod.rs"}"] pub mod smoltcp;\n'
                'pub mod ports { pub use crate::smoltcp; }\n'
                f'#[path = "{module}"] pub mod coupling;\n'
                'fn main() {}\n')
            status, output = run(args.verus, root, case)
            if not status or "postcondition not satisfied" not in output:
                raise AssertionError(case + ": expected the RFC refinement obligation to fail:\n" + output)
            print(case + ": inverted RFC-refinement claim rejected")


if __name__ == "__main__":
    main()
