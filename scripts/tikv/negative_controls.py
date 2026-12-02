#!/usr/bin/env python3
"""Negative controls of TiKV's I/O records (docs/ghost-log/tikv/coupling.md §4.42, TIO) and of its run theorem (§4.43,
TIO-5): one mutation of the port at a time; each must FAIL. A verifier control copies `src/` to a scratch directory (under /dev/shm), mutates the copy and
verifies the one function the mutation is in (in the full crate, at the default rlimit), so the checkout is never
touched and up to `--jobs` controls run at once. A LINT control mutates the checkout in place, runs
scripts/io_boundary_lint.py, and restores the file; it must report the mutation.

  scripts/tikv/negative_controls.py [--verus PATH] [--jobs N] [CONTROL ...]
      (controls: tio-send, tio-content, tio-recv, tio-c-recv, tio-c-unrecorded, tio-c-noticket, tio-c-caller, tio-lint,
       tio5-ticket, tio5-fresh, tio5-handed, tio5-home, tio5-p1, tio5-req,
       tio6-early, tio6-hist, tio6-claim, tio6-fresh, tio6-instants, tio6-ticket,
       cio-among, cio-noscope, cio-mark, cio-slice, cio-client)
"""
import concurrent.futures, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
VERUS = os.path.expanduser("~/.local/verus-shim/verus-1018")
SCHED = "src/ports/tikv/storage/txn/scheduler.rs"
GHOST = "src/ports/tikv/storage/txn/sched_ghost.rs"
M_SCHED = "ports::tikv::storage::txn::scheduler"
M_GHOST = "ports::tikv::storage::txn::sched_ghost"
RUNM = "src/ports/tikv/surface/run_model.rs"
M_RUNM = "ports::tikv::surface::run_model"
GLOG = "src/protocol/TiKV/ghost_log.rs"
STORE = "src/ports/tikv/storage/txn/sched_store.rs"
M_STORE = "ports::tikv::storage::txn::sched_store"

# name: (file, text, replacement, module or "LINT", function, what)
CONTROLS = {
    "tio-send": (SCHED,
        "            outs.cross(seq![x]); // [TIO-1] the reply crossed\n", "",
        M_SCHED, "*execute_recorded*",
        "the sequential reply interface hands the reply over without crossing the send record"),
    "tio-content": (SCHED,
        "Handed::Result { pr }, rep }; // [TIO-4c] what crosses\n        self.execute(pr);\n        proof {\n            outs.cross",
        "Handed::Result { pr: ProcessResult::Res }, rep }; // [TIO-4c] what crosses\n        self.execute(pr);\n        proof {\n            outs.cross",
        M_SCHED, "*execute_recorded*",
        "the sequential reply interface records another result than the one it handed over"),
    "tio-recv": (SCHED,
        "            self.ins.borrow_mut().cross(seq![cg]);\n", "",
        M_SCHED, "Host::arrive",
        "the sequential arrival schedules a request the receive record does not hold"),
    "tio-c-recv": (GHOST,
        "        g.ins.cross(seq![cmd]); // [TIO-4] the request crossed\n", "",
        M_GHOST, "ghost_store_arrive",
        "the concurrent arrival event: a pending arrival the receive record does not hold"),
    "tio-c-unrecorded": (GHOST,
        "        tk is Some ==> tk->Some_0.id() == inv.constant().pend_id && tk->Some_0.value() == x.rep->Some_0,\n",
        "        tk is Some ==> tk->Some_0.id() == inv.constant().pend_id,\n",
        M_GHOST, "ghost_store_hand_over",
        "the concurrent hand-over crosses a reply the ticket is not for: a reply with no record in the history"),
    "tio-c-noticket": (SCHED,
        "&details, Tracked(tok), Ghost(rep_g), Tracked(tk));", "&details, Tracked(tok), Ghost(rep_g), Tracked(None));",
        M_SCHED, "CHost::effect",
        "the concurrent effect hands its status reply over without the ticket of its record"),
    "tio-c-caller": (SCHED,
        "        requires self.wf(),\n    {\n        self.sched.host_deadline_exceeded(cid);\n",
        "        requires self.wf(),\n    {\n        self.sched.host_deadline_exceeded(cid);\n"
        "        proof { super::sched_ghost::ghost_store_hand_over(self.sched.inv.borrow(), arbitrary(), None, arbitrary()); } // control\n",
        "LINT", None,
        "no way past: the concurrent hand-over's crossing called where no reply is handed over (`CHost::deadline`)"),
    "tio-lint": (SCHED,
        "        proof { crate::ports::tikv::surface::store::lemma_replied_refl(self.outs@@, None); } // [TIO-3]\n"
        "        let ghost h0 = *self;\n        let ghost s0 = self.sched.inner;\n        proof { lemma_slots_num(); }\n"
        "        let r = self.sched.next_ready();",
        "        proof { crate::ports::tikv::surface::store::lemma_replied_refl(self.outs@@, None); } // [TIO-3]\n"
        "        proof { self.outs.borrow_mut().cross(Seq::<Option<crate::ports::tikv::surface::store::Reply>>::empty()); } // control\n"
        "        let ghost h0 = *self;\n        let ghost s0 = self.sched.inner;\n        proof { lemma_slots_num(); }\n"
        "        let r = self.sched.next_ready();",
        "LINT", None,
        "no way past: the send record extended outside its wrappers (in `run_next`; it verifies, the lint stands in the way)"),
    # [TIO-5] the run theorem: what the stores record and the premises it rests on
    "tio5-ticket": (RUNM,
        "            ||| f == Fact::Ticket(t, cts)\n", "",
        M_RUNM, "lemma_commit_label_of_cmd",
        "a commit request without its ticket: the primary's commit segment claims a fact the request does not carry"),
    "tio5-fresh": (SCHED,
        "    h.e.log().len() == 0 && h.ins@@.len() == 0\n", "    h.e.log().len() == 0\n",
        M_SCHED, "lemma_seg_served",
        "a host run from a store handed requests before it: a segment may serve a request no call of the run was handed"),
    "tio5-handed": (SCHED,
        "exists|cmd: Command| #[trigger] h0.ins@@.contains(cmd) && cmd_ticketed(h0.e.env(), cmd)",
        "exists|cmd: Command| #[trigger] cmd_ticketed(h0.e.env(), cmd)",
        M_SCHED, "lemma_seg_served",
        "a host call whose new segments serve a request it was never handed"),
    "tio5-home": (GLOG,
        "            // the primary's store replies with the status it holds\n            &&& !is_env(cfg, i) && c.dom().contains(t) && primary_home(cfg, t) == i\n",
        "            // the primary's store replies with the status it holds\n            &&& !is_env(cfg, i) && c.dom().contains(t)\n",
        M_SCHED, "lemma_status_home",
        "any store may record a transaction's status: a status reply from a store that is not the primary's"),
    "tio5-p1": (RUNM,
        "    &&& timing_ok(r)\n", "",
        M_RUNM, "lemma_seg_stamps_mono",
        "a store's calls may overlap (no P1): its segments' stamps out of order"),
    "tio5-req": (RUNM,
        "            && runs[j].ts[y] < runs[i].ts[x])\n", "            )\n",
        M_RUNM, "lemma_evidence_earlier",
        "a request may carry a commit status before the primary's call that handed it out began"),
    # [TIO-6] the concurrent host's run (coupling.md §4.44)
    "tio6-early": (STORE,
        "        &&& b1.served->Some_0 < b0.ins\n", "        &&& b1.served->Some_0 < ins.len()\n",
        M_STORE, "lemma_chost_seg_served",
        "a history update may serve a request handed in after it"),
    "tio6-hist": (GHOST,
        "        super::sched_store::lemma_run_push(g.store@.cfg, log, g.ins@, outs0, g.hist, log, g.ins@, g.outs@, None, false, g.store@.env); // [TIO-6] the hand-over's boundary\n"
        "        g.hist = g.hist.push(super::sched_store::Bound { log: log.len(), ins: g.ins@.len(), outs: g.outs@.len(), served: None, sl: false, env: g.store@.env });\n", "",
        M_GHOST, "ghost_store_hand_over",
        "the concurrent hand-over crosses the send record without extending the run"),
    "tio6-claim": (GHOST,
        "        crate::ports::tikv::surface::run_model::slice_eff(old(st_half)@.env, old(tok).value()->Taken_0.spec_cmd()) ==>\n"
        "            crate::ports::tikv::surface::run_model::segs_claim(old(st_half)@.cfg, old(st_half)@.log, st1.log, old(tok).value()->Taken_0.spec_cmd()),\n    ensures\n        old(slot_half)@.contains_key(cid),",
        "    ensures\n        old(slot_half)@.contains_key(cid),",
        M_GHOST, "ghost_ctx_effect",
        "the concurrent effect records segments with no account of the facts they claim"),
    "tio6-fresh": (STORE,
        "    &&& x.hist.len() >= 2 && x.hist[0].log == 0\n", "    &&& x.hist.len() >= 2\n",
        M_STORE, "lemma_chost_seg_step",
        "a concurrent run from a store with a history: a segment no step of the run recorded"),
    "tio6-instants": (STORE,
        "    &&& crate::protocol::ghost_log_exec::timing_ok(chost_trun(x))\n}", "}",
        M_STORE, "lemma_chost_shape",
        "the atomic steps' instants in no order"),
    "tio6-ticket": (GHOST,
        "        tok.value() is Taken, tok.value()->Taken_0.has_cmd(),\n    ensures t.id() == inv.constant().srv_id",
        "        tok.value() is Done, tok.value()->Done_0.has_cmd(),\n    ensures t.id() == inv.constant().srv_id",
        M_GHOST, "ghost_store_served",
        "a served-request ticket for a command that is no longer live"),
    # [CIO] IOMatch at an atomic step of the concurrent host's run (coupling.md §4.51), and the concurrent hosts on the
    # specification's messages (dist-spec.md §7.7)
    "cio-among": (STORE,
        "    crate::protocol::ghost_log_io::recvd_within(x.ins.take(b0.ins as int), x.ins.take(b1.ins as int), b0.log as int,\n",
        "    crate::protocol::ghost_log_io::recvd_among(x.ins.take(b0.ins as int), x.ins.take(b1.ins as int), b0.log as int,\n",
        M_STORE, "theorem_chost_step",
        "the request a concurrent effect serves was handed in by that same atomic step"),
    "cio-noscope": (STORE,
        "    requires crun_ok(cfg, x), 0 <= c < x.hist.len() - 1,\n    ensures cstep_sent(x, c), cstep_recvd(cfg, x, c), cstep_serves(cfg, x, c),",
        "    requires run_inv(cfg, x.st.log, x.ins, x.outs, x.hist), 0 <= c < x.hist.len() - 1,\n    ensures cstep_sent(x, c), cstep_recvd(cfg, x, c), cstep_serves(cfg, x, c),",
        M_STORE, "theorem_chost_step",
        "the receive half at every atomic step with no premise of scope (an async decision's segment names no request)"),
    "cio-mark": (GHOST,
        "Some(u as nat), sl, st1.env); // [TIO-6] the update's boundary\n",
        "Some(u as nat), true, st1.env); // [TIO-6] the update's boundary\n",
        M_GHOST, "ghost_ctx_effect",
        "the concurrent effect marks its boundary first-slice whatever its command"),
    "cio-slice": (STORE,
        "            && (sl ==> crate::ports::tikv::surface::run_model::slice_eff(env, ins0[served->Some_0 as int]) // [CIO-1]\n                && crate::ports::tikv::surface::run_model::segs_claim(cfg, log0, log1, ins0[served->Some_0 as int])),",
        "            && (sl ==> crate::ports::tikv::surface::run_model::segs_claim(cfg, log0, log1, ins0[served->Some_0 as int])),",
        M_STORE, "lemma_run_push",
        "a boundary marked first-slice whose request is not a first-slice effect at the step's environment"),
    "cio-client": (STORE,
        "        crate::ports::tikv::surface::msg_run::client_ok(cfg, env),\n", "",
        M_STORE, "theorem_chosts_tikv_msg",
        "the concurrent hosts' run theorem on messages with no send guard at the client"),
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
    work = tempfile.mkdtemp(prefix=f"tikv-nc-{name}-", dir="/dev/shm" if os.path.isdir("/dev/shm") else None)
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
