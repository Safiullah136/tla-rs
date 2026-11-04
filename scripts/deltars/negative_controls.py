#!/usr/bin/env python3
"""Negative controls of the delta-rs proof (docs/ghost-log/delta-rs/coupling.md): undo one fix of the port in a scratch
copy, verify it stand-alone, and report the obligations Verus rejects. Each control must FAIL; the fixed port verifies.

  scripts/deltars/negative_controls.py [--verus PATH] [CONTROL ...]     (controls: d1, d3)
"""
import os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1018")

def undo_d1(port):
    """D1: drop the own-entry read-back in the loop's AlreadyExists arm (the pin's code)."""
    p = os.path.join(port, "kernel/transaction/mod.rs")
    s = open(p).read()
    start = s.index("                                // [fix D1] The version may be this transaction's own commit")
    end = s.index("                                proof { lemma_not_landed(sv0, *sv, version as int, attempt_bytes); } // [port, diff-2]")
    s = s[:start] + s[end:]
    s = s.replace("                                proof { lemma_not_landed(sv0, *sv, version as int, attempt_bytes); } // [port, diff-2]\n", "")
    open(p, "w").write(s)

def undo_d3(port):
    """D3: count only Removes with dataChange = true in both removal checks (the pin's code)."""
    p = os.path.join(port, "kernel/transaction/conflict_checker.rs")
    s = open(p).read()
    a = ("                removed_files_with_data_change.push(r.clone());\n"
         "                if deleted_read_overlap.is_none() && read_file_path.contains(&r.path) {\n"
         "                    deleted_read_overlap = Some(r.clone());\n"
         "                }\n")
    assert s.count(a) == 1
    s = s.replace(a, "                if r.data_change {\n" + a + "                }\n")
    b = "                winning_deleted_files.insert(r.path.clone());\n"
    assert s.count(b) == 1
    s = s.replace(b, "                if r.data_change {\n" + b + "                }\n")
    open(p, "w").write(s)

CONTROLS = {"d1": undo_d1, "d3": undo_d3}

def run(name, verus):
    work = tempfile.mkdtemp(prefix=f"deltars-neg-{name}-")
    shutil.copytree(os.path.join(ROOT, "src/ports/deltars"), os.path.join(work, "deltars"))
    shutil.copytree(os.path.join(ROOT, "src/protocol/Delta"), os.path.join(work, "Delta"))
    open(os.path.join(work, "lib.rs"), "w").write(
        "#![feature(allocator_api)]\n#![allow(unused_imports, non_snake_case, dead_code, unused_variables, unused_mut, non_camel_case_types)]\n"
        "use vstd::prelude::*;\npub mod protocol {\n    #[path = \"" + work + "/Delta/mod.rs\"]\n    pub mod Delta;\n}\n"
        "pub mod ports {\n    #[path = \"" + work + "/deltars/mod.rs\"]\n    pub mod deltars;\n}\n")
    CONTROLS[name](os.path.join(work, "deltars"))
    r = subprocess.run([verus, "--crate-type=lib", "lib.rs", "--cfg", "deltars_standalone"], cwd=work,
                       capture_output=True, text=True)
    out = r.stdout + r.stderr
    errs = re.findall(r"^error: ([^\n]*)\n\s*--> ([^\n]*)", out, re.M)
    res = re.search(r"verification results:: (\d+) verified, (\d+) errors", out)
    print(f"== {name}: {res.group(0) if res else 'no result'}")
    for e, loc in errs:
        print(f"   {e}  @ {loc.replace(work + '/', '')}")
    shutil.rmtree(work)
    return res is not None and int(res.group(2)) > 0

if __name__ == "__main__":
    args = sys.argv[1:]
    verus = VERUS
    if args[:1] == ["--verus"]:
        verus, args = args[1], args[2:]
    ok = all(run(c, verus) for c in (args or CONTROLS))
    print("all controls fail as expected" if ok else "A CONTROL VERIFIED: the proof does not depend on that fix")
    sys.exit(0 if ok else 1)
