#!/usr/bin/env python3
"""Negative controls: each bug the proof is said to confirm, put back, must fail verification.

    python3 src/ports/mako/negative.py [--verus PATH] [--keep]

For every entry of MUTANTS this copies core/src to a temporary directory, reverts one fix
(or drops the premise that excludes one bug) by exact text replacement, and runs Verus on
the copy exactly as verify.sh runs it on the core. A control passes when the unchanged copy
verifies with 0 errors and every mutant fails with an error whose text names the expected
obligation. The spec export verify.sh builds (target/spec-export) must exist: run verify.sh
first. Nothing in the tree is modified.
"""
import argparse
import concurrent.futures as cf
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
CORE = HERE / "core" / "src"

# name -> (what is put back, [(file, old, new)], text the failure must mention)
MUTANTS = {
    "OUT-payload": (
        "the AppendEntries payload cleared before the tick hands it to the shell (the output coupling of 2026-10-16)",
        [("heartbeat.rs",
          "        let ghost sv = send;  // [M12]\n"
          "        let ghost sends0 = tick.sends_@;  // [M12]\n"
          "        tick.sends_.push(send);",
          "        send.cmds_ = Vec::new();\n"
          "        send.terms_ = Vec::new();\n"
          "        send.entry_term_ = 0;\n"
          "        let ghost sv = send;  // [M12]\n"
          "        let ghost sends0 = tick.sends_@;  // [M12]\n"
          "        tick.sends_.push(send);")],
        "payload_ok(",
    ),
    "B17": (
        "the round end without the premise that the server leads",
        [("heartbeat.rs",
          "old(core).ginv() && old(core).gated_ && is_leader == old(core).is_leader_ && is_leader ==> {",
          "old(core).ginv() && old(core).gated_ && is_leader == old(core).is_leader_ ==> {")],
        "log_inv(",
    ),
    "B5": (
        "no leadership/term re-check where the AppendEntries is built (F3 removed)",
        [("heartbeat.rs",
          "        if !core.is_leader_ || core.current_term_ != core.round_.term() {\n"
          "            break;\n"
          "        }\n"
          "        let send_commit_index",
          "        let send_commit_index")],
        "replay(l).role is Leader",
    ),
    "B3": (
        "vote replies counted by number, as mako-dev's tally does (F1 removed)",
        [("election.rs",
          "        &&& self.yes_ as int + self.no_ as int == self.voters_.spec_len()\n"
          "        &&& self.voters_.wf()",
          "        &&& self.voters_.wf()"),
         ("election.rs",
          "            final(self).spec_yes_count() == old(self).spec_yes_count()\n"
          "                + (if !old(self).spec_has(voter) && granted { 1int } else { 0int }),\n"
          "    {\n"
          "        if !self.voters_.insert(voter) {\n"
          "            return;\n"
          "        }",
          "            granted && old(self).spec_yes_count() < u64::MAX ==>\n"
          "                final(self).spec_yes_count() == old(self).spec_yes_count() + 1,\n"
          "            !granted ==> final(self).spec_yes_count() == old(self).spec_yes_count(),\n"
          "    {\n"
          "        let _ = self.voters_.insert(voter);"),
         # counters capped instead of growing without bound, so the copy compiles; the
         # original's u64 counters cannot overflow in practice either
         ("election.rs",
          "        if granted {\n"
          "            self.yes_ += 1;\n"
          "        } else {\n"
          "            self.no_ += 1;\n"
          "        }",
          "        if granted {\n"
          "            if self.yes_ < u64::MAX { self.yes_ += 1; }\n"
          "        } else {\n"
          "            if self.no_ < u64::MAX { self.no_ += 1; }\n"
          "        }")],
        "votes.spec_yes_count() == yes_set.len()",
    ),
    "B16": (
        "a value-less entry may be proposed (the has_value premise dropped)",
        [("node.rs",
          "old(self).ginv() && old(self).is_leader_ && has_value ==> final(self).ginv(),",
          "old(self).ginv() && old(self).is_leader_ ==> final(self).ginv(),"),
         ("node.rs",
          "if pre.ginv() && pre.is_leader_ && has_value {",
          "if pre.ginv() && pre.is_leader_ {"),
         ("coupling.rs",
          "Event::Propose { has_value, .. } => self.is_leader_ && has_value,",
          "Event::Propose { has_value, .. } => self.is_leader_,")],
        "e.spec_has_value()",
    ),
    "B4": (
        "decoded entry terms not validated (F4's term >= 1 dropped from the decoder contract)",
        [("node.rs",
          "                ==> #[trigger] final(terms)@[k] == self.spec_entries()[k].spec_term()\n"
          "                    && final(terms)@[k] >= 1,",
          "                ==> #[trigger] final(terms)@[k] == self.spec_entries()[k].spec_term(),")],
        "decoded_terms_@[j] >= 1",
    ),
}

# Second-level variants: the B3 and B4 mutants with the intermediate invariant that
# first catches them relaxed, to show which protocol obligation stands behind it.
DEEPER = {
    "B3-quorum": ("B3", [("node.rs",
                          "                votes.spec_yes_count() == yes_set.len(),",
                          "                votes.spec_yes_count() >= yes_set.len(),")],
                  "yes.len() >= n_total as int / 2"),
    "B4-match": ("B4", [("node.rs",
                         "            forall|j: int| 0 <= j < decoded_count ==> "
                         "#[trigger] core.decoded_terms_@[j] >= 1,\n",
                         "")],
                 "local_term == incoming_term"),
}


def apply(src: pathlib.Path, edits):
    for name, old, new in edits:
        p = src / name
        text = p.read_text()
        n = text.count(old)
        if n != 1:
            raise SystemExit(f"negative: edit in {name} matches {n} times; the core changed")
        p.write_text(text.replace(old, new))


def run(verus, export, src: pathlib.Path):
    cmd = [verus, "--crate-type=lib", str(src / "lib.rs"),
           "--extern", f"glr={export / 'libglr.rlib'}", "--import", f"glr={export / 'glr.vir'}",
           "--expand-errors"]
    out = subprocess.run(cmd, capture_output=True, text=True)
    log = out.stdout + out.stderr
    (src.parent / "verus.log").write_text(log)
    m = re.findall(r"verification results:: (\d+) verified, (\d+) errors", log)
    return (int(m[-1][0]), int(m[-1][1])) if m else None, log


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verus", default=os.environ.get("VERUS_PATH", "verus"))
    ap.add_argument("--keep", action="store_true", help="keep the temporary copies")
    args = ap.parse_args()
    export = pathlib.Path(os.environ.get("SPEC_EXPORT_DIR", HERE / "target" / "spec-export"))
    if not (export / "glr.vir").is_file() or not (export / "libglr.rlib").is_file():
        sys.exit(f"negative: no spec export in {export}; run verify.sh first")

    tmp = pathlib.Path(tempfile.mkdtemp(prefix="mako-negative-"))
    jobs = {"baseline": ([], None)}
    for name, (_, edits, expect) in MUTANTS.items():
        jobs[name] = (edits, expect)
    for name, (base, edits, expect) in DEEPER.items():
        jobs[name] = (MUTANTS[base][1] + edits, expect)
    for name, (edits, _) in jobs.items():
        shutil.copytree(CORE, tmp / name / "src")
        apply(tmp / name / "src", edits)

    # NEGATIVE_JOBS caps the parallel Verus runs (the default runs every mutant at once)
    with cf.ThreadPoolExecutor(max_workers=int(os.environ.get("NEGATIVE_JOBS", len(jobs)))) as pool:
        results = dict(zip(jobs, pool.map(lambda n: run(args.verus, export, tmp / n / "src"), jobs)))

    ok = True
    counts, _ = results["baseline"]
    base_ok = counts is not None and counts[1] == 0
    ok &= base_ok
    print(f"baseline   {'PASS' if base_ok else 'FAIL'}  {counts}")
    for name, (edits, expect) in jobs.items():
        if name == "baseline":
            continue
        counts, log = results[name]
        failed = counts is not None and counts[1] > 0
        named = expect in log
        good = failed and named
        ok &= good
        what = MUTANTS[name][0] if name in MUTANTS else f"{DEEPER[name][0]} with its first invariant relaxed"
        print(f"{name:<10} {'PASS' if good else 'FAIL'}  {counts}  rejected: {failed}, "
              f"names `{expect}`: {named}  ({what})")
    if args.keep:
        print(f"negative: copies and logs kept in {tmp}")
    else:
        shutil.rmtree(tmp)
    print("negative: ok" if ok else "negative: FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
