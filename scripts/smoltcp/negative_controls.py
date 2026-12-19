#!/usr/bin/env python3
"""Negative controls of smoltcp's step-level IOMatch against the log (docs/ghost-log/theory/contract-framework.md §8.6,
smoltcp/coupling.md §14): one mutation of the port at a time; each must FAIL. A control copies `src/` (and, for a STEP
control, `scripts/`) to a scratch directory under /dev/shm and mutates the copy, so the checkout is never touched.
A verifier control verifies the one function the mutation is in (full crate, default rlimit). A STEP control runs
the step-contract check (`scripts/locality/audit_surface_check.sh`), which must report a `missing-log` step.

  scripts/smoltcp/negative_controls.py [--verus PATH] [--jobs N] [CONTROL ...]
      (controls: sm8-def, sm8-step, sm8-sends, sm8-recv)
"""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1018")
TCP = "src/ports/smoltcp/socket/tcp.rs"
M_TCP = "ports::smoltcp::socket::tcp"

# name: (file, text, replacement, module or "STEP", function, what)
CONTROLS = {
    "sm8-def": (TCP,
        "        &&& self.emitted_gain(s0, s1)\n        &&& sent_equal(s0, s1, io_seg(), sends)\n",
        "        &&& self.emitted_gain(s0, s1)\n",
        "STEP", None,
        "the definition without half 2: `emitted` states the record's change only (`dispatch` no longer reaches the log)"),
    "sm8-step": (TCP,
        "            recvd_among(old(self).recvd_io(), self.recvd_io(), old(self).ghost_log().len() as int, self.ghost_log(), rx_reads()),\n            // [A24] IOMatch at the step",
        "            // [A24] IOMatch at the step",
        "STEP", None,
        "one step without the statement: `process` does not state its receive half against the log"),
    "sm8-sends": (TCP,
        "        &&& sent_equal(s0, s1, io_seg(), sends)\n", "        &&& sent_equal(s0, s1, io_seg(), sends + sends)\n",
        M_TCP, "lemma_emitted_parts",
        "the send record's gain is not the call's new `Send`s (each counted twice)"),
    "sm8-recv": (TCP,
        "            recvd_among(old(self).recvd_io(), self.recvd_io(), old(self).ghost_log().len() as int, self.ghost_log(), rx_reads()),\n            // [A24] IOMatch at the step",
        "            recvd_among(old(self).recvd_io(), self.recvd_io(), 0, self.ghost_log(), rx_reads()),\n            // [A24] IOMatch at the step",
        M_TCP, "Socket::process",
        "every receipt of the whole log, not only this call's, reads the segment handed in"),
}


def mutate(path, a, b):
    s = open(path).read()
    assert s.count(a) == 1, (path, s.count(a), a[:80])
    open(path, "w").write(s.replace(a, b))


def run(name, verus):
    path, a, b, module, func, what = CONTROLS[name]
    work = tempfile.mkdtemp(prefix=f"smoltcp-nc-{name}-", dir="/dev/shm" if os.path.isdir("/dev/shm") else None)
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
