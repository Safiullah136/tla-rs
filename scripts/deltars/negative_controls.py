#!/usr/bin/env python3
"""Negative controls of the delta-rs proof (docs/ghost-log/delta-rs/coupling.md): undo one fix of the port in a scratch
copy, verify it stand-alone, and report the obligations Verus rejects. Each control must FAIL; the fixed port verifies.

  scripts/deltars/negative_controls.py [--verus PATH] [CONTROL ...]     (controls: d1, d2, d3, nocheck, spec-d3, spec-noread,
                                                                         dl7-norecord, dl7-version, dl7-nolands, dl7-conflict, dl7-vacuity)
"""
import os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1018")

def undo_d1(port):
    """D1: drop the own-entry read-back in the loop's AlreadyExists arm (the pin's code)."""
    p = os.path.join(port, "kernel/transaction/mod.rs")
    s = open(p).read()
    start = s.index("                                // [fix D1] The version may be this transaction's own commit")
    tail = ("                                proof { // [port, diff-2]\n"
            "                                    lemma_not_landed(sv0, *sv, version as int, attempt_bytes);\n")
    end = s.index(tail)
    s = s[:start] + "                                proof { // [port, diff-2]\n" + s[end + len(tail):]
    open(p, "w").write(s)

def undo_d2(port):
    """D2: after losing version 0 to another creator, continue into the retry loop with a snapshot at the latest version
    (the pin's code, `mod.rs:836-844`), instead of reporting the conflict. The proof steps unrelated to D2 are kept."""
    p = os.path.join(port, "kernel/transaction/mod.rs")
    s = open(p).read()
    fix = ("                            proof { // [port, diff-2]\n"
           "                                lemma_not_landed(sv0, *sv, 0, commit_or_bytes->LogBytes_0);\n"
           "                                assert(put_lost(*sv, 0));\n"
           "                            }\n"
           "                            return Err(TransactionError::CommitConflict(CommitConflictError::MetadataChanged).into());\n")
    assert s.count(fix) == 1
    pin = ("                            proof { lemma_not_landed(sv0, *sv, 0, commit_or_bytes->LogBytes_0); assert(put_lost(*sv, 0)); }\n"
           "                            attempt_number = 2;\n"
           "                            let latest_version: Version = log_store.get_latest_version(0).await?;\n"
           "                            let ghost sv2 = *sv;\n"
           "                            let snap = EagerSnapshot::try_new(log_store.as_ref(), Some(latest_version), sv).await?;\n"
           "                            proof { lemma_grows_absent(sv2, *sv); lemma_prefix_trans(sv0.h@@, sv2.h@@, sv.h@@); lemma_puts_grow(K, sv2, *sv); lemma_wl_grow(*wl, K, sv2, *sv); }\n"
           "                            snap\n")
    s = s.replace(fix, pin)
    open(p, "w").write(s)

def no_check(port):
    """Vacuity: the loop accepts every winning version without running the conflict checker. The landing obligation
    must then fail (a version is not shown `checked`)."""
    p = os.path.join(port, "kernel/transaction/mod.rs")
    s = open(p).read()
    a = "                                match conflict_checker.check_conflicts() {\n"
    assert s.count(a) == 1
    s = s.replace(a, "                                match Ok::<(), CommitConflictError>(()) {\n")
    open(p, "w").write(s)

def undo_d3(port):
    """D3: count only Removes with dataChange = true in the remove-vs-remove check (the pin's code). The read-vs-remove
    check keeps that filter in the fixed port too (#3982, fixes.md decision B)."""
    p = os.path.join(port, "kernel/transaction/conflict_checker.rs")
    s = open(p).read()
    b = "                winning_deleted_files.insert(r.path.clone());\n"
    assert s.count(b) == 1
    s = s.replace(b, "                if r.data_change {\n" + b + "                }\n")
    open(p, "w").write(s)

def spec_d3(port):
    """D3 in the spec: the remove-vs-remove rule counts only Removes with dataChange (the pin's rule). P5b (every
    Remove names a live file) must fail in the commit step; lemma_d3's counterexample stops being one."""
    p = os.path.join(os.path.dirname(port), "Delta/model.rs")
    s = open(p).read()
    a = "    || (exists|f: int| #[trigger] w.removes.contains_key(f) && t.removes.contains_key(f))\n"
    assert s.count(a) == 1
    s = s.replace(a, "    || (exists|f: int| #[trigger] data_change(w.removes).contains(f) && t.removes.contains_key(f))\n")
    open(p, "w").write(s)

def spec_noread(port):
    """Vacuity of P3: without the read-vs-remove rule, the rows a transaction read can be deleted under it; theorem_p3
    must fail."""
    p = os.path.join(os.path.dirname(port), "Delta/model.rs")
    s = open(p).read()
    a = "    || (exists|f: int| #[trigger] data_change(w.removes).contains(f) && (t.whole || reads(log, t).contains(f)))\n"
    assert s.count(a) == 1
    s = s.replace(a, "")
    open(p, "w").write(s)

# --- DL7 (roadmap.md §9): the writer's ghost log and the send rule ---

def _sub(port, rel, a, b):
    p = os.path.join(port, rel)
    s = open(p).read()
    assert s.count(a) == 1, a
    open(p, "w").write(s.replace(a, b))

PUT2 = "wl_put(wl, Ghost(K), Ghost(*sv), Ghost(version as int), Ghost(attempt_bytes));"

def dl7_norecord(port):
    """The send rule: the loop hands a request to the store without recording it. The send interface's precondition
    (`put_recorded`) must fail."""
    _sub(port, "kernel/transaction/mod.rs", "                        " + PUT2 + " // [port, DL7-2] certified and recorded, before the put\n", "")

def dl7_version(port):
    """The record is for another version than the one put (and the guarantee was shown for)."""
    _sub(port, "kernel/transaction/mod.rs", PUT2, PUT2.replace("version as int", "version as int - 1"))

def dl7_nolands(port):
    """Certification: an attempt recorded without the loop's guarantee (`lands`). The segment cannot be certified as
    the writer's action (`guar`)."""
    _sub(port, "coupling/writer.rs", "        lands(K, sv.h@@.take(v), b),\n        owner(b) == sv.me@,", "        owner(b) == sv.me@,")

def dl7_conflict(port):
    """A writer tells `Conflict` while one of its requests may still land (a delayed put)."""
    _sub(port, "coupling/writer.rs", "        o is Conflict ==> absent(sv.h@@, sv.me@) && puts_lost(sv),", "        o is Conflict ==> absent(sv.h@@, sv.me@),")

def dl7_vacuity(port):
    """Vacuity of the end-to-end theorem: its premises do not prove false."""
    _sub(port, "coupling/dist_bridge.rs", "    (sched, ds)\n}", "    assert(false);\n    (sched, ds)\n}")

CONTROLS = {"dl7-norecord": dl7_norecord, "dl7-version": dl7_version, "dl7-nolands": dl7_nolands, "dl7-conflict": dl7_conflict,
            "dl7-vacuity": dl7_vacuity, "d1": undo_d1, "d2": undo_d2, "d3": undo_d3, "nocheck": no_check, "spec-d3": spec_d3, "spec-noread": spec_noread}

def run(name, verus):
    work = tempfile.mkdtemp(prefix=f"deltars-neg-{name}-")
    shutil.copytree(os.path.join(ROOT, "src/ports/deltars"), os.path.join(work, "deltars"))
    shutil.copytree(os.path.join(ROOT, "src/protocol/Delta"), os.path.join(work, "Delta"))
    lib = ("#![feature(allocator_api)]\n#![allow(unused_imports, non_snake_case, dead_code, unused_variables, unused_mut, non_camel_case_types)]\n"
           "#![verifier::deprecated_postcondition_mut_ref_style(true)]\n#![recursion_limit = \"512\"]\n"
           "use vstd::prelude::*;\npub mod protocol {\n    #[path = \"" + work + "/Delta/mod.rs\"]\n    pub mod Delta;\n")
    # the library modules the distributed spec and the writer's log stand on (DL7)
    for m in ["ghost_log_core", "ghost_log_local", "ghost_log_compose", "ghost_log_run", "ghost_log_exec", "ghost_log_node", "ghost_log_handle"]:
        lib += "    #[path = \"" + os.path.join(ROOT, "src/protocol", m + ".rs") + "\"]\n    pub mod " + m + ";\n"
    lib += "}\npub mod ports {\n    #[path = \"" + work + "/deltars/mod.rs\"]\n    pub mod deltars;\n}\n"
    open(os.path.join(work, "lib.rs"), "w").write(lib)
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
