#!/usr/bin/env python3
"""Negative controls of the delta-rs proof (docs/ghost-log/delta-rs/coupling.md): undo one fix of the port in a scratch
copy, verify it stand-alone, and report the obligations Verus rejects. Each control must FAIL; the fixed port verifies.

  scripts/deltars/negative_controls.py [--verus PATH] [CONTROL ...]     (controls: d1, d2, d3, nocheck, spec-d3, spec-noread,
                                                                         dl7-norecord, dl7-version, dl7-nolands, dl7-conflict, dl7-vacuity,
                                                                         dl8-put-nocross, dl8-read-nocross, dl8-replay-nocross, dl8-stale,
                                                                         dl8-noentry, dl8-reading, dl8-lint,
                                                                         dl9-put-view, dl9-rx-reads, dl9-nostate, dl9-step,
                                                                         dl10-told-nocross, dl10-told-wrong, dl10-list-nocross)
  A LINT control runs scripts/io_boundary_lint.py on the tree (mutated in place, then restored) instead of the verifier.
  The STEP control (dl9-step) does the same with a VIR dump and scripts/locality/step_contracts.py.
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
           "                            let latest_version: Version = log_store.get_latest_version(0, sv).await?;\n"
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

# --- DL8 (roadmap.md §10): the I/O boundary on the library's records ---

def dl8_put_nocross(port):
    """The send wrapper forwards the put and does not cross the request: the record does not gain it (`sent_gains`,
    and `grows_except`'s equation on `puts`, fail at `put_opts`)."""
    _sub(port, "shims/object_store.rs", "            sv.puts.borrow_mut().cross(seq![(h0.take(v), b)]); // [DL8, A24]\n", "")

def dl8_read_nocross(port):
    """The read wrapper returns the store's answer without crossing it (`recvd_gains`, `rx_grows` fail)."""
    _sub(port, "logstore/mod.rs", "            sv.recvd.borrow_mut().cross(seq![x]); // [DL8] the answer crosses\n", "")

def dl8_replay_nocross(port):
    """The snapshot's `update` replays the store's versions without crossing the answer (`rx_grows` fails at `update`,
    and the commit loop loses `rx_known` after it)."""
    p = os.path.join(port, "kernel/snapshot.rs")
    s = open(p).read()
    k = s.index("host_snapshot_update(self, log_store, version, sv).await;")
    a = "            sv.recvd.borrow_mut().cross(seq![x]); // [DL8] the replay crosses\n"
    j = s.index(a, k)
    open(p, "w").write(s[:j] + s[j + len(a):])

def dl8_stale(port):
    """An answer crosses with the view from before it (the put's request time): the record's last answer no longer
    tells the view (`rx_known`), so the log cannot learn the view it acts on."""
    _sub(port, "shims/object_store.rs", "                known: sv.h@@ };", "                known: h0 };")

def dl8_noentry(port):
    """The real entry starts the commit loop without the snapshot's answer crossing: the writer acts on a history no
    answer told it (`lemma_wl_fresh`'s `rx_known` fails)."""
    _sub(port, "kernel/transaction/mod.rs",
         "            sv.recvd.borrow_mut().cross(seq![x]); // the snapshot's history crosses as the store's first answer\n", "")

def dl8_reading(port):
    """The run model reads an answer as a message that is not the history it told (the empty one): the log's receipts
    (the views it learned) are no longer among the answers' readings (`recvs_answered` fails where the log learns)."""
    _sub(port, "coupling/writer.rs", "    DMsg::Hist { to: i, h: dh(a.known) }", "    DMsg::Hist { to: i, h: dh(Seq::<Bytes>::empty()) }")

def dl9_put_view(port):
    """[contract-framework 8.6] The step reads a put as another writer's request: the puts are then not the log's sends
    (`lemma_io_step`, the send half, *equal*)."""
    _sub(port, "coupling/writer.rs", "    |p: (Seq<Bytes>, Bytes)| put_msg(i, p)", "    |p: (Seq<Bytes>, Bytes)| put_msg(i + 1, p)")

def dl9_rx_reads(port):
    """The step's receive reading asks more than the invariant gives (every receipt reads the snapshot's answer):
    `lemma_io_step`, the receive half, must fail."""
    _sub(port, "coupling/writer.rs", "(a matches Some(x) ==> recv_of()(e) == Some(ans_msg(i, x)))",
         "(a matches Some(x) ==> recv_of()(e) == Some(ans_msg(i, x)) && x.answer is Snapshot)")

def dl9_nostate(port):
    """The step's statement is claimed without the invariant's record against the log (`io_ok`): `lemma_io_step` must
    fail."""
    _sub(port, "coupling/writer.rs", "    requires io_ok(wl, sv),\n    ensures io_step(wl, sv),", "    ensures io_step(wl, sv),")

LINT = "LINT"
STEP = "STEP"

def dl10_told_nocross(port):
    """[A26] The outcome is told in the log and returned, and does not cross the application record (`wl_done`'s
    `told_step` fails at `wl_finish`)."""
    _sub(port, "coupling/writer.rs", "        wl.told.borrow_mut().cross(seq![o]); // [A26] the outcome crosses to the application with the return\n", "")

def dl10_told_wrong(port):
    """[A26] The record gains an outcome other than the one told (`Unknown` whatever the result): `told_step` fails."""
    _sub(port, "coupling/writer.rs", "        wl.told.borrow_mut().cross(seq![o]); // [A26]", "        wl.told.borrow_mut().cross(seq![model::Outcome::Unknown]); // [A26]")

def dl10_list_nocross(port):
    """[A26] The listing's wrapper returns the store's answer without crossing it (`recvd_gains`, `rx_grows` fail)."""
    _sub(port, "logstore/mod.rs", "            sv.recvd.borrow_mut().cross(seq![x]); // [A26] the answer crosses\n", "")

def dl9_step():
    """The entry returns without stating its I/O against the log: `scripts/locality/step_contracts.py --check` must
    report it (run in place on the tree with a VIR dump, then restored)."""
    return ("src/ports/deltars/kernel/transaction/mod.rs",
            "            crate::ports::deltars::coupling::writer::io_step(out.2@, out.1@),\n", "")

def dl8_lint():
    """No way past: the receive record extended outside its wrappers (in the committer). It verifies (nothing crosses),
    so only `scripts/io_boundary_lint.py` stands in the way: run in place on the tree, then restored."""
    return ("src/ports/deltars/logstore/committer.rs",
            "        match (self.strategy, payload) {\n",
            "        proof { sv.recvd.borrow_mut().cross(Seq::<crate::ports::deltars::coupling::store::SAns>::empty()); } // control\n"
            "        match (self.strategy, payload) {\n")

CONTROLS = {"dl7-norecord": dl7_norecord, "dl7-version": dl7_version, "dl7-nolands": dl7_nolands, "dl7-conflict": dl7_conflict,
            "dl7-vacuity": dl7_vacuity, "d1": undo_d1, "d2": undo_d2, "d3": undo_d3, "nocheck": no_check, "spec-d3": spec_d3, "spec-noread": spec_noread,
            "dl8-put-nocross": dl8_put_nocross, "dl8-read-nocross": dl8_read_nocross, "dl8-replay-nocross": dl8_replay_nocross,
            "dl8-stale": dl8_stale, "dl8-noentry": dl8_noentry, "dl8-reading": dl8_reading, "dl8-lint": LINT,
            "dl9-put-view": dl9_put_view, "dl9-rx-reads": dl9_rx_reads, "dl9-nostate": dl9_nostate, "dl9-step": STEP,
            "dl10-told-nocross": dl10_told_nocross, "dl10-told-wrong": dl10_told_wrong, "dl10-list-nocross": dl10_list_nocross}

def run_lint(name):
    rel_path, a, b = dl8_lint()
    p = os.path.join(ROOT, rel_path)
    orig = open(p).read()
    assert orig.count(a) == 1, a
    open(p, "w").write(orig.replace(a, b))
    try:
        r = subprocess.run([sys.executable, "scripts/io_boundary_lint.py"], cwd=ROOT, capture_output=True, text=True)
    finally:
        open(p, "w").write(orig)
    lines = r.stdout.strip().splitlines()
    print(f"== {name}: lint exit {r.returncode}; {lines[-1] if lines else ''}")
    for line in lines[:-1]:
        print(f"   {line}")
    return r.returncode != 0

def run_step(name, verus):
    rel_path, a, b = dl9_step()
    p = os.path.join(ROOT, rel_path)
    orig = open(p).read()
    assert orig.count(a) == 1, a
    work = tempfile.mkdtemp(prefix="deltars-neg-step-")
    open(p, "w").write(orig.replace(a, b))
    try:
        subprocess.run([verus, "--crate-type=dylib", "src/lib.rs", "--no-verify", "--log", "vir", "--log", "vir-option=no_type",
                        "--log-dir", os.path.join(work, "vir"), "--triggers-mode", "silent"], cwd=ROOT, capture_output=True, text=True)
        subprocess.run([sys.executable, "scripts/locality/parse_vir.py", os.path.join(work, "vir/crate.vir"), os.path.join(work, "funcs.json")],
                       cwd=ROOT, capture_output=True, text=True)
        r = subprocess.run([sys.executable, "scripts/locality/step_contracts.py", os.path.join(work, "funcs.json"), "delta-rs", "--check"],
                           cwd=ROOT, capture_output=True, text=True)
    finally:
        open(p, "w").write(orig)
        shutil.rmtree(work)
    hit = [l for l in r.stdout.splitlines() if "delta-rs" in l and "into_future_entry" in l and ("send" in l or "recv" in l)]
    print(f"== {name}: step check exit {r.returncode}; {'; '.join(x.strip() for x in hit)}")
    return r.returncode != 0 and len(hit) > 0

def run(name, verus):
    if CONTROLS[name] == LINT:
        return run_lint(name)
    if CONTROLS[name] == STEP:
        return run_step(name, verus)
    work = tempfile.mkdtemp(prefix=f"deltars-neg-{name}-")
    shutil.copytree(os.path.join(ROOT, "src/ports/deltars"), os.path.join(work, "deltars"))
    shutil.copytree(os.path.join(ROOT, "src/protocol/Delta"), os.path.join(work, "Delta"))
    lib = ("#![feature(allocator_api)]\n#![allow(unused_imports, non_snake_case, dead_code, unused_variables, unused_mut, non_camel_case_types)]\n"
           "#![verifier::deprecated_postcondition_mut_ref_style(true)]\n#![recursion_limit = \"512\"]\n"
           "use vstd::prelude::*;\npub mod protocol {\n    #[path = \"" + work + "/Delta/mod.rs\"]\n    pub mod Delta;\n")
    # the library modules the distributed spec and the writer's log stand on (DL7)
    for m in ["ghost_log_core", "ghost_log_local", "ghost_log_compose", "ghost_log_run", "ghost_log_exec", "ghost_log_node", "ghost_log_handle",
              "ghost_log_io"]:  # [DL8] the I/O records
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
