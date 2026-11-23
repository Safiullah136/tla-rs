#!/usr/bin/env python3
"""Negative controls of Timely's I/O records (docs/ghost-log/timely/roadmap.md §13, A24): one mutation of the port at a
time; each must FAIL. A verifier control copies `src/` to a scratch directory (under /dev/shm), mutates the copy and
verifies the one function the mutation is in (in the full crate, at the default rlimit), so the checkout is never
touched and up to `--jobs` controls run at once. A LINT control mutates the checkout in place, runs
scripts/io_boundary_lint.py, and restores the file; it must report the mutation.

  scripts/timely/negative_controls.py [--verus PATH] [--jobs N] [CONTROL ...]
      (controls: tmio-send, tmio-content, tmio-recv, tmio-recv-content, tmio-lint-cross, tmio-lint-raw)
"""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1018")
BC = "src/ports/timely/progress/broadcast.rs"
M_BC = "ports::timely::progress::broadcast"

# name: (file, text, replacement, module or "LINT", function, what)
CONTROLS = {
    "tmio-send": (BC,
        "                self.gsent.borrow_mut().cross(seq![m]);\n", "",
        M_BC, "Progcaster::send",
        "the caster hands a batch to the transport without crossing the send record"),
    "tmio-content": (BC,
        "                let ghost m = batch_msg(self.shape(), compacted);\n",
        "                let ghost m = ZMset::<(int, T)>::empty();\n",
        M_BC, "Progcaster::send",
        "the caster records another batch than the one it hands to the transport"),
    "tmio-recv": (BC,
        "                self.grecvd.borrow_mut().cross(seq![m]);\n", "",
        M_BC, "Progcaster::recv",
        "the caster takes a delivered message without crossing the receive record"),
    "tmio-recv-content": (BC,
        "                let ghost m = (message.payload.0 as int, message.payload.1 as int, batch_msg(self.shape(), message.payload.2@));\n",
        "                let ghost m = (message.payload.1 as int, message.payload.0 as int, batch_msg(self.shape(), message.payload.2@));\n",
        M_BC, "Progcaster::recv",
        "the caster records a delivered message under another sender"),
    "tmio-lint-cross": (BC,
        "    pub closed spec fn spec_source(&self) -> int { self.source as int }\n",
        "    pub closed spec fn spec_source(&self) -> int { self.source as int }\n"
        "    pub proof fn extra(tracked &mut self) { self.gsent.borrow_mut().cross(Seq::empty()); } // control\n",
        "LINT", None,
        "no way past: the send record extended outside the two wrappers"),
    "tmio-lint-raw": (BC,
        "            let channel = self.channel_identifier;\n",
        "            let channel = self.channel_identifier;\n"
        "            let _x = self.channel.push(None, Ghost(ZMset::<(int, T)>::empty()), Ghost(false)); // control\n",
        "LINT", None,
        "no way past: the transport's pusher called outside `send` (here in `recv`)"),
}


def mutate(path, a, b):
    s = open(path).read()
    assert s.count(a) == 1, (path, s.count(a), a[:80])
    open(path, "w").write(s.replace(a, b))


def run_lint(name):
    path, a, b, _, _, what = CONTROLS[name]
    p = os.path.join(ROOT, path)
    orig = open(p).read()
    try:
        mutate(p, a, b)
        r = subprocess.run([sys.executable, "scripts/io_boundary_lint.py"], cwd=ROOT, capture_output=True, text=True)
    finally:
        open(p, "w").write(orig)
    lines = r.stdout.strip().splitlines()
    report = [f"== {name} ({what}): lint exit {r.returncode}; {lines[-1] if lines else ''}"] + [f"   {l}" for l in lines[:-1]]
    return r.returncode != 0, report


def run_verus(name, verus):
    path, a, b, module, func, what = CONTROLS[name]
    work = tempfile.mkdtemp(prefix=f"timely-nc-{name}-", dir="/dev/shm" if os.path.isdir("/dev/shm") else None)
    try:
        shutil.copytree(os.path.join(ROOT, "src"), os.path.join(work, "src"))
        mutate(os.path.join(work, path), a, b)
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
    for n in [n for n in names if CONTROLS[n][3] == "LINT"]:
        good, report = run_lint(n)
        ok &= good
        print("\n".join(report), flush=True)
    vnames = [n for n in names if CONTROLS[n][3] != "LINT"]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        for good, report in ex.map(lambda n: run_verus(n, verus), vnames):
            ok &= good
            print("\n".join(report), flush=True)
    print("all controls rejected" if ok else "A CONTROL WAS NOT REJECTED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
