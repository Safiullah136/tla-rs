#!/usr/bin/env python3
"""Negative controls of Qdrant's agreement log (docs/ghost-log/qdrant/roadmap.md §10, QD9): one mutation of the port
at a time, verified in the full crate (the port depends on the raft-rs port); each must FAIL. The mutation is made in
place and undone, so run it in a clean checkout of its own (it refuses a dirty tree).

  scripts/qdrant/negative_controls.py [--verus PATH] [CONTROL ...]
      (controls: qd9-norecord, qd9-noscope, qd9-incomplete, qd9-otherresult, qd9-vacuity)
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1018")
ENTRY = "src/ports/qdrant/host/entry.rs"
BRIDGE = "src/ports/qdrant/host/dist_bridge.rs"

# name -> (file, text, replacement, module to verify, what the control shows)
CONTROLS = {
    "qd9-norecord": (ENTRY, "                al_apply::<QM>(self.agree.log.borrow_mut(), operation, result);\n", "",
        "ports::qdrant::host::entry",
        "the send rule: an answer handed out with no segment recorded (the notifier's precondition)"),
    "qd9-noscope": (ENTRY, " && crate::ports::qdrant::agree::p3_scope(m0.storage(), actx, operation)\n", "\n",
        "ports::qdrant::host::entry",
        "certification: a segment recorded for an operation outside the machine's scope"),
    "qd9-incomplete": (ENTRY, "            && (result is Ok || !(result->Err_0 is ServiceError));\n        proof {\n            if rec {\n                lemma_machine(",
        "            ;\n        proof {\n            if rec {\n                lemma_machine(",
        "ports::qdrant::host::entry",
        "StateMatch: a segment recorded for an application that did not complete (a service error)"),
    "qd9-otherresult": (ENTRY, "al_apply::<QM>(self.agree.log.borrow_mut(), operation, result);",
        "al_apply::<QM>(self.agree.log.borrow_mut(), operation, Ok(true));",
        "ports::qdrant::host::entry",
        "IOMatch at the send: the answer recorded is not the one handed out"),
    "qd9-vacuity": (BRIDGE, "    (sched, ds)\n}", "    assert(false);\n    (sched, ds)\n}",
        "ports::qdrant::host::dist_bridge",
        "vacuity: the end-to-end theorem's premises do not prove false"),
}

def run(name, verus):
    path, a, b, module, what = CONTROLS[name]
    p = os.path.join(ROOT, path)
    orig = open(p).read()
    assert orig.count(a) == 1, (name, orig.count(a))
    open(p, "w").write(orig.replace(a, b))
    try:
        r = subprocess.run([verus, "--crate-type=dylib", "src/lib.rs", "--verify-module", module], cwd=ROOT,
                           capture_output=True, text=True)
    finally:
        open(p, "w").write(orig)
    out = r.stdout + r.stderr
    errs = re.findall(r"^error: ([^\n]*)\n\s*--> ([^\n]*)", out, re.M)
    res = re.search(r"verification results:: (\d+) verified, (\d+) errors", out)
    print(f"== {name} ({what}): {res.group(0) if res else 'no result'}", flush=True)
    for e, loc in errs:
        if "aborting" not in e:
            print(f"   {e}  @ {loc}", flush=True)
    return res is not None and int(res.group(2)) > 0

if __name__ == "__main__":
    args = sys.argv[1:]
    verus = VERUS
    if args[:1] == ["--verus"]:
        verus, args = args[1], args[2:]
    if subprocess.run(["git", "status", "--porcelain", "src"], cwd=ROOT, capture_output=True, text=True).stdout.strip():
        sys.exit("src/ has changes: run the controls in a clean checkout")
    ok = all([run(c, verus) for c in (args or CONTROLS)])
    print("all controls fail as expected" if ok else "A CONTROL VERIFIED: the proof does not depend on that obligation")
    sys.exit(0 if ok else 1)
