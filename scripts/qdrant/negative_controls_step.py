#!/usr/bin/env python3
"""Negative controls of Qdrant's step-level IOMatch against the log (docs/ghost-log/theory/contract-framework.md §8.6,
qdrant/host.md §10): one mutation of the port at a time; each must FAIL. A control copies `src/` (and, for a STEP
control, `scripts/` and `docs/`) to a scratch directory under /dev/shm and mutates the copy, so the checkout is never
touched. A verifier control verifies the one function the mutation is in (full crate, default rlimit). A STEP control
runs the step-contract check (`scripts/locality/audit_surface_check.sh`), which must report a `missing-log` step.
(The I/O records' own controls are in `negative_controls.py`.)

  scripts/qdrant/negative_controls_step.py [--verus PATH] [--jobs N] [CONTROL ...]
      (controls: qd8-def, qd8-step, qd8-order, qd8-range)
"""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1018")
AG = "src/ports/qdrant/host/agreement.rs"
EN = "src/ports/qdrant/host/entry.rs"
M_AG = "ports::qdrant::host::agreement"

# name: (file, text, replacement, module or "STEP", function, what)
CONTROLS = {
    "qd8-def": (AG,
        "    &&& crate::protocol::ghost_log_io::recvd_among(r0, r1, o0.len() as int, op_entries(me, o1), rx_reads())\n", "",
        "STEP", None,
        "the definition without half 2 in the library's form: `rx_step` keeps only the case's own equation"),
    "qd8-step": (EN,
        "            crate::protocol::ghost_log_io::sent_equal(old(self).responses_s()@@, final(self).responses_s()@@, super::resp_id(), answers_since(old(self).history(), final(self).history())),\n            old(self).rx_inv() ==>",
        "            old(self).rx_inv() ==>",
        "STEP", None,
        "one step without the statement: `apply_normal_entry` does not state its send half against the history"),
    "qd8-order": (AG,
        "    &&& rx_msgs(crate::protocol::ghost_log_io::gain(r0, r1)) == op_entries(me, o1).skip(o0.len() as int)\n",
        "    &&& rx_msgs(crate::protocol::ghost_log_io::gain(r0, r1)) == op_entries(me, o1)\n",
        M_AG, "lemma_rx_step",
        "the readings a step gained are the whole agreement log, not its new entries"),
    "qd8-range": (AG,
        "    &&& crate::protocol::ghost_log_io::recvd_among(r0, r1, o0.len() as int, op_entries(me, o1), rx_reads())\n",
        "    &&& crate::protocol::ghost_log_io::recvd_among(r0, r1, 0, op_entries(me, o1), rx_reads())\n",
        M_AG, "lemma_rx_step",
        "every entry of the agreement log, not only this step's, reads an entry the record gained in this step"),
}


def mutate(path, a, b):
    s = open(path).read()
    assert s.count(a) == 1, (path, s.count(a), a[:80])
    open(path, "w").write(s.replace(a, b))


def run(name, verus):
    path, a, b, module, func, what = CONTROLS[name]
    work = tempfile.mkdtemp(prefix=f"qdrant-nc-{name}-", dir="/dev/shm" if os.path.isdir("/dev/shm") else None)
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
