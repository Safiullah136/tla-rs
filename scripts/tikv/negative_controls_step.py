#!/usr/bin/env python3
"""Negative controls of TiKV's step-level IOMatch against the log (docs/ghost-log/theory/contract-framework.md §8.6,
tikv/coupling.md §4.46): one mutation of the port at a time; each must FAIL. A control copies `src/` (and, for a STEP
control, `scripts/` and `docs/`) to a scratch directory under /dev/shm and mutates the copy, so the checkout is never
touched. A verifier control verifies the one function the mutation is in (full crate, default rlimit). A STEP control
runs the step-contract check (`scripts/locality/audit_surface_check.sh`), which must report a `missing-log` step.
(The I/O records' and the run theorems' controls are in `negative_controls.py`.)

  scripts/tikv/negative_controls_step.py [--verus PATH] [--jobs N] [CONTROL ...]
      (controls: tk8-def, tk8-step, tk8-before, tk8-gain)
"""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1018")
SCHED = "src/ports/tikv/storage/txn/scheduler.rs"
M_SCHED = "ports::tikv::storage::txn::scheduler"
SENT = "    &&& crate::protocol::ghost_log_io::sent_among(h0.outs@@, h1.outs@@, crate::ports::tikv::surface::store::out_rec(h1.e.log()))\n"
RECV = "    &&& crate::protocol::ghost_log_io::recvd_within(h0.ins@@, h1.ins@@, h0.e.log().len() as int, h1.e.log(), rm::seg_reads(h0.e.cfg(), h0.e.env()))\n"

# name: (file, text, replacement, module or "STEP", function, what)
CONTROLS = {
    "tk8-def": (SCHED, SENT, "",
        "STEP", None,
        "the definition without half 2: `host_call` does not state the send half against the history (the three reply steps)"),
    "tk8-step": (SCHED,
        "            host_call(*old(self), *self), // [TIO-5c] one call of a store, as the run model reads it\n    {\n        let ghost h0 = *self;\n        let ghost s0 = self.sched.inner;\n        self.sched.host_deadline_exceeded(",
        "    {\n        let ghost h0 = *self;\n        let ghost s0 = self.sched.inner;\n        self.sched.host_deadline_exceeded(",
        "STEP", None,
        "one step without the statement: `deadline` does not name `host_call`"),
    "tk8-before": (SCHED, SENT, SENT.replace("out_rec(h1.e.log())", "out_rec(h0.e.log())"),
        M_SCHED, "lemma_call_effect",
        "a reply handed out is matched in the history before the step (a commit's status is recorded by the step itself)"),
    "tk8-gain": (SCHED, RECV, RECV.replace("recvd_within", "recvd_among"),
        M_SCHED, "lemma_call_effect",
        "the segments a step records read a request the same step was handed (the request arrived at an earlier step)"),
}


def mutate(path, a, b):
    s = open(path).read()
    assert s.count(a) == 1, (path, s.count(a), a[:80])
    open(path, "w").write(s.replace(a, b))


def run(name, verus):
    path, a, b, module, func, what = CONTROLS[name]
    work = tempfile.mkdtemp(prefix=f"tikv-nc-{name}-", dir="/dev/shm" if os.path.isdir("/dev/shm") else None)
    try:
        shutil.copytree(os.path.join(ROOT, "src"), os.path.join(work, "src"))
        mutate(os.path.join(work, path), a, b)
        if module == "STEP":
            shutil.copytree(os.path.join(ROOT, "scripts"), os.path.join(work, "scripts"))
            shutil.copytree(os.path.join(ROOT, "docs"), os.path.join(work, "docs"))
            r = subprocess.run(["scripts/locality/audit_surface_check.sh", verus, os.path.join(work, "out")],
                               cwd=work, capture_output=True, text=True)
            out = r.stdout + r.stderr
            gaps = [l for l in out.splitlines() if "missing-log" in l]
            report = [f"== {name} ({what}): step check exit {r.returncode}, {len(gaps)} missing-log line(s)"]
            report += [f"   {l.strip()[:200]}" for l in gaps[:4]]
            return r.returncode != 0 and len(gaps) > 0, report
        r = subprocess.run([verus, "--crate-type=dylib", "src/lib.rs", "--verify-only-module", module, "--verify-function", func],
                           cwd=work, capture_output=True, text=True)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    out = r.stdout + r.stderr
    errs = re.findall(r"^error: ([^\n]*)\n\s*--> ([^\n]*)", out, re.M)
    res = re.search(r"verification results:: (\d+) verified, (\d+) errors", out)
    report = [f"== {name} ({what}): {res.group(0) if res else 'no result'}"]
    report += [f"   {e}  @ {loc.replace(work + '/', '')}" for e, loc in errs if "aborting" not in e]
    if not res:
        report += [f"   {l}" for l in out.strip().splitlines()[-5:]]
    return res is not None and int(res.group(2)) > 0, report


def main():
    args = sys.argv[1:]
    verus, jobs = VERUS, 3
    while args[:1] in (["--verus"], ["--jobs"]):
        if args[0] == "--verus":
            verus = args[1]
        else:
            jobs = int(args[1])
        args = args[2:]
    names = args or list(CONTROLS)
    ok = True
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        for good, report in ex.map(lambda n: run(n, verus), names):
            ok &= good
            print("\n".join(report), flush=True)
    print("all controls rejected" if ok else "A CONTROL WAS NOT REJECTED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
