#!/usr/bin/env python3
"""diff-2 lint (A6): the instrumentation of the raft-rs port only adds proof.

Rule (docs/ghost-log/raftrs/port-audit.md §7): from the A2 baseline on, every added line under
src/ports/raftrs must be ghost -- a `proof { }` block, an `assert`, a `let ghost`, a `Ghost(..)`
argument, a `requires` / `ensures` / `invariant` / `decreases` clause, a `spec fn` / `proof fn`
item, a `#[verifier ..]` attribute, or a call to a ghost-only method -- and no line may be
removed. Executable rewrites are allowed only when registered: the changed line, or the line
right above it, carries a `[port, T<n>]` tag (the transformation classes of port-audit §2), or a
`[fix F<n>]` tag (a deliberate change of behaviour, recorded in docs/ghost-log/raftrs/fixes.md).

    scripts/port_diff2_lint.py                 # check, exit 1 on unregistered exec changes
    scripts/port_diff2_lint.py --base <rev>    # another baseline
    scripts/port_diff2_lint.py --stats         # the ghost / exec line inventory (audit §10)
    scripts/port_diff2_lint.py --port openraft # the openraft port (O4; base: O6 first item, 0de40df5)
    scripts/port_diff2_lint.py --base <rev> --path src/ports/tikv --own-dirs surface/,shims/  # another port (TiKV, port-audit §4.42)

For openraft the port is seeded (scripts/port_seed_openraft.py), so the lint runs on the regenerated
files: the O4 instrumentation lives in scripts/port_openraft_o4.py, and an executable rewrite is
registered by an `[O<n>, T<n>]` tag. The port-own files (the coupling module, the shims, the module
wiring) and the generated test files are outside the rule.

The classification is syntactic; a line it cannot place is reported, never silently accepted.
"""
import argparse
import re
import subprocess
import sys
from collections import Counter

BASE = "36c7b17c"  # port(A2 close): the last commit before the A3 instrumentation
PATH = "src/ports/raftrs"
# [O4] the openraft port: base, path, the port-own files (no openraft original, or hand-written shims)
OPENRAFT = {
    "base": "0de40df5",  # openraft O6 first item: the last commit before the O4 instrumentation
    "path": "src/ports/openraft",
    "own_dirs": ("src/ports/openraft/coupling/", "src/ports/openraft/shims/"),
    "own_files": {"src/ports/openraft/mod.rs"} | {f"src/ports/openraft/{d}/mod.rs" for d in
                  ("base", "batch", "config", "core", "display_ext", "errors", "raft", "replication", "storage")},
    "register": re.compile(r"\[(O\d+(-\w+)?,\s*T\d+|T\d+\b)"),
}
# The port's own files (no raft-rs original): the coupling layer, the alpha view, the bridge to
# the composition theorem, the shims, the module wiring, and ([A13]) the read outputs' witnesses.
# Not subject to the only-add-proof rule.
PORT_OWN = {"coupling.rs", "alpha.rs", "compose_bridge.rs", "shims.rs", "mod.rs", "outputs.rs", "certs.rs",
            "views.rs", "scope.rs", "couple.rs", "bindings.rs", "scope_gen.rs", "views_gen.rs",  # [A16] surface/
            "step.rs",  # [A19] surface/step.rs, the step template
            "crash_run.rs", "crash_fold.rs", "crash_induct.rs",  # [B45, M5] the crash composition (verification only)
            "exec_bridge.rs",  # [A20-3] the run model's bridge
            "app_bridge.rs",  # [A26-1] the application channel's theorems (proof only)
            "node.rs",  # [A26-2] the node as a host holds it (generated: scripts/raftrs_node_gen.py)
            "compact.rs"}  # [A23] host compaction: lemmas and the run theorem with compactions (proof only)
# Hand-written replacement modules (diff-1 ledger §4: the proto shell is T2, the error shell is
# T8/T9): edits there are diff-1 work, registered as a whole.
WHOLE_FILE_T = {"eraftpb.rs": "T2", "errors.rs": "T8"}

GHOST_CALL = re.compile(
    r"^\s*(self\.|self\.state\.|self\.engine\.state\.|self\.engine\.|state\.)?(ghost_[a-z_]+|record_[a-z_]+|ghost_set|ghost_send|ghost_emit|ghost_set_if|ghost_send_if|ghost_accept_append|"
    r"open_recv|open_recv_if|open_tick|close_seg_done|close_seg_done_if|settle|reopen_recv_if|"
    r"lemma_[a-z0-9_]+|Self::lemma_[a-z0-9_]+|[A-Za-z_:]*::lemma_[a-z0-9_]+)\s*\(")
# [A19] and a continuation line of a `broadcast use` list (a lemma, a group or an axiom by path)
GHOST_START = re.compile(r"^\s*(proof\s*\{|assert\s*\(|assert\s+forall|assert_seqs_equal|reveal|broadcast use|[\w:]+::(lemma_|group_|axiom_)\w+\s*[,;])")
GHOST_LINE = re.compile(
    r"^\s*(let\s+ghost\b|let\s+tracked\b|#\[verifier|#!\[verifier|requires\b|ensures\b|invariant\b|decreases\b|"
    r"(pub(\(\w+\))?\s+)?(open\s+|closed\s+|uninterp\s+)?(spec|proof)\s+fn\b|ghost\s+)")
CONTRACT_KW = re.compile(r"^\s*(requires|ensures|invariant|decreases)\b")
SPEC_SYNTAX = re.compile(r"(==>|&&&|\|\|\||forall\||exists\||\bold\(|@\b|@\.|@\[|\bspec_[a-z_]+\(|\bis\s+[A-Z][A-Za-z]+\b|\bas\s+int\b|\bas\s+nat\b|\bint\b)")
REGISTER = re.compile(r"\[(port,\s*T\d|port,\s*A\d|0b-\d|A[2-7](-\d)?[ \]]|A7 B\d|fix,?\s*F\d)")
GHOST_TAG = re.compile(r"\[(A[0-9]|0b-|A7|A3|A4|A5)")
COMMENT = re.compile(r"^\s*(//|/\*|\*)")
# [A19] `step_contract! {` / `} // step_contract!` wrap a method in the step template (surface/step.rs), which adds
# contract clauses only: structure, like `verus! {`.
STRUCT_OK = re.compile(r"^\s*(use\s|pub use\s|verus!\s*\{|\}\s*//\s*verus!|step_contract!\s*\{\s*$|\}\s*//\s*step_contract!|[\{\}\)\];,]+\s*(//.*)?$|where\b|#\[(derive|allow|inline|cfg|doc)|pub\s+(struct|enum)\s|impl\b)")
ATTR_REMOVAL_OK = re.compile(r"^\s*#\[verifier::external_body\]")


def hunks(diff_text):
    """Yield (file, [(kind, text, newline_no)]) per hunk; kind in {'+','-',' '}; the line number is
    the position in the new file ('-' lines carry the number of the next new line)."""
    fname = None
    cur = None
    new_no = 0
    for line in diff_text.splitlines():
        if line.startswith("+++ "):
            fname = line[6:] if line.startswith("+++ b/") else line[4:]
            continue
        if line.startswith("--- ") or line.startswith("diff ") or line.startswith("index "):
            continue
        m = re.match(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@", line)
        if m:
            if cur is not None:
                yield cur
            cur = (fname, [])
            new_no = int(m.group(1))
            continue
        if cur is None:
            continue
        if line and line[0] in "+- ":
            cur[1].append((line[0], line[1:], new_no))
            if line[0] != "-":
                new_no += 1
        elif line.startswith("\\"):
            continue
    if cur is not None:
        yield cur


def ghost_regions(path):
    """Line numbers (1-based) of the current file that lie inside a proof block, an
    `assert .. by { }` block, a spec/proof fn item, a contract clause list, or a multi-line
    ghost call / Ghost(..) literal. Computed on the whole file, so a hunk that starts inside
    such a region is classified right."""
    try:
        text = open(path, encoding="utf-8").read().split("\n")
    except OSError:
        return set()
    ghost = set()
    cdepth = 0
    depth = 0          # brace depth inside the current ghost block
    mode = None        # 'block' (proof/assert-by/item), 'contract', 'call'
    paren = 0
    for i, line in enumerate(text, 1):
        st = line.strip()
        if mode == "block":
            ghost.add(i)
            depth += line.count("{") - line.count("}")
            if depth <= 0:
                mode = None
            continue
        if mode == "call":
            ghost.add(i)
            paren += line.count("(") - line.count(")") + line.count("{") - line.count("}")
            if paren <= 0:
                mode = None
            continue
        if mode == "head":
            ghost.add(i)
            if "{" in line:
                depth = line.count("{") - line.count("}")
                mode = "block" if depth > 0 else None
            elif st.endswith(";"):
                mode = None   # a body-less declaration (a trait's spec / proof fn)
            continue
        if mode == "contract":
            if (st.startswith("{") and cdepth == 0) or re.match(r"^(pub(\(\w+\))?\s+)?(fn|proof fn|spec fn)\b", st):
                mode = None
                if st.startswith("{"):
                    continue
            else:
                ghost.add(i)
                cdepth += line.count("{") - line.count("}")
                if cdepth < 0:
                    cdepth = 0
                continue
        if st.startswith("proof {") or st.startswith("proof{"):
            ghost.add(i); depth = line.count("{") - line.count("}")
            if depth > 0: mode = "block"
            continue
        if re.match(r"^(pub(\(\w+\))?\s+)?(open\s+|closed\s+|uninterp\s+)?(broadcast\s+)?(spec|proof)\s+fn\b", st) or st.startswith("pub assume_specification"):
            ghost.add(i); depth = line.count("{") - line.count("}")
            if "{" not in line:
                mode = "head"
            elif depth > 0:
                mode = "block"
            continue
        if re.match(r"^(assert\s*\(|assert\s+forall|assert_seqs_equal)", st):
            ghost.add(i); d = line.count("{") - line.count("}"); p2 = line.count("(") - line.count(")")
            if d > 0: mode = "block"; depth = d
            elif p2 > 0: mode = "call"; paren = p2
            continue
        if re.match(r"^(requires|ensures|invariant|decreases)\b", st):
            ghost.add(i)
            if not st.endswith("{"):
                mode = "contract"
                cdepth = line.count("{") - line.count("}")
            continue
        if re.match(r"^(let\s+ghost\b|let\s+tracked\b|ghost\s|tracked\s)", st) or re.match(r"^[\w.]+\s*=\s*Ghost\(", st) or re.match(r"^\w+:\s*Ghost\(", st):
            ghost.add(i); p2 = line.count("(") - line.count(")") + line.count("{") - line.count("}")
            if p2 > 0: mode = "call"; paren = p2
            continue
        if GHOST_CALL.match(line):
            ghost.add(i); p2 = line.count("(") - line.count(")") + line.count("{") - line.count("}")
            if p2 > 0: mode = "call"; paren = p2
            continue
        if re.match(r"^#!?\[verifier", st):
            ghost.add(i)
    return ghost


def strip_ghost_args(text):
    """`f(a, Ghost(x), Ghost(y))` reads as `f(a)`: ghost arguments erased."""
    t = re.sub(r",\s*Ghost\([^()]*(\([^()]*\))*[^()]*\)", "", text)
    t = re.sub(r"Ghost\([^()]*(\([^()]*\))*[^()]*\)\s*,\s*", "", t)
    return t.strip()


def strip_named_return(text):
    """`-> (r: T)` reads as `-> T` (return naming for a contract); trailing `{` dropped."""
    t = re.sub(r"->\s*\((\w+):\s*([^()]*(\([^()]*\))?[^()]*)\)", r"-> \2", text)
    t = re.sub(r"\bfor (\w+) in \w+: ", r"for \1 in ", t)   # [O4] a named for-loop iterator is ghost
    return t.rstrip().rstrip("{").rstrip(";").rstrip(",").rstrip()


def classify_hunk(lines3, regions=frozenset(), state=None):
    """Return list of (kind, text, category) for the '+' and '-' lines of one hunk.

    The proof / item / contract state is tracked over context lines too, so a `+` line inside a
    `proof { }` block or an `ensures` list whose opener is unchanged is still ghost.
    """
    out = []
    in_proof = False
    depth = 0
    in_item = False
    item_depth = 0
    in_contract = False
    in_reg = False       # inside a registered executable item (a whole added fn / loop / block)
    reg_depth = 0
    reg_indent = None    # registration by a tag comment: lines indented at least this far
    recent_plus = []     # the last few lines (a doc-comment block carries its tag a few lines up)
    if state is not None:
        reg_indent = state.get("reg_indent")
        recent_plus = state.get("recent_plus", [])
    lines = [(k, t) for k, t, _ in lines3]
    minus_texts = [t for k, t in lines if k == "-"]
    plus_norm = {strip_named_return(t) for k, t in lines if k == "+"}
    minus_noghost = {strip_ghost_args(t) for t in minus_texts}

    def indent(t):
        return len(t) - len(t.lstrip(" "))

    for kind, text, lno in lines3:
        s = text.strip()
        if kind == " ":
            # keep the block state in step with unchanged lines
            if in_proof:
                depth += text.count("{") - text.count("}")
                if depth <= 0:
                    in_proof = False
            elif in_item:
                item_depth += text.count("{") - text.count("}")
                if item_depth <= 0 and "}" in text:
                    in_item = False
            elif s.startswith("proof {") or (GHOST_START.match(text) and text.count("{") > text.count("}")):
                depth = text.count("{") - text.count("}")
                in_proof = depth > 0
            elif re.match(r"^\s*(pub\s+)?(open\s+|closed\s+|uninterp\s+)?(spec|proof)\s+fn\b", text):
                item_depth = text.count("{") - text.count("}")
                in_item = not (item_depth <= 0 and "}" in text and "{" in text)
            elif CONTRACT_KW.match(text):
                in_contract = not s.endswith("{")
            elif in_contract and (s.startswith("{") or s == "}" or s.startswith("pub fn") or s.startswith("fn ")):
                in_contract = False
            if in_reg:
                reg_depth += text.count("{") - text.count("}")
                if reg_depth <= 0:
                    in_reg = False
            if reg_indent == -1 and s != "" and not COMMENT.match(text):
                reg_indent = indent(text)
            elif reg_indent is not None and reg_indent >= 0 and s != "" and indent(text) < reg_indent:
                reg_indent = None
            recent_plus.append(text)
            continue
        if kind == "-":
            if s == "" or COMMENT.match(text) or ATTR_REMOVAL_OK.match(text) or CONTRACT_KW.match(text) \
                    or GHOST_LINE.match(text) or GHOST_START.match(text) or STRUCT_OK.match(text) \
                    or (s.endswith(",") and (SPEC_SYNTAX.search(text) or ".wf()" in text or ".inv()" in text)) \
                    or s.startswith(("&&&", "|||")):   # a spec clause: no executable Rust starts this way
                cat = "removed:ok"
            elif strip_named_return(text) in plus_norm:
                cat = "removed:named-return"
            elif strip_ghost_args(text) in {strip_ghost_args(t) for k, t in lines if k == "+"} or re.sub(r"^\s*let\s+\w+\s*=\s*", "", strip_ghost_args(text)) in {re.sub(r"^\s*let\s+\w+\s*=\s*", "", strip_ghost_args(t)) for k, t in lines if k == "+"}:
                cat = "removed:ghost-args"
            elif any(REGISTER.search(t) for k, t in lines):
                cat = "removed:rewrite"   # the hunk carries a registered rewrite
            else:
                cat = "removed:UNREGISTERED"
            out.append((kind, text, cat))
            continue
        # '+' line
        tagged_here = bool(REGISTER.search(text))
        tagged_above = any(REGISTER.search(t) for t in recent_plus[-6:])
        if lno in regions and not in_reg:
            cat = "ghost:region"
            recent_plus.append(text)
            out.append((kind, text, cat))
            continue
        if in_proof:
            cat = "ghost:proof"
            depth += text.count("{") - text.count("}")
            if depth <= 0:
                in_proof = False
        elif in_item:
            cat = "ghost:item"
            item_depth += text.count("{") - text.count("}")
            if item_depth <= 0 and "}" in text:
                in_item = False
        elif in_reg:
            cat = "exec:registered"
            reg_depth += text.count("{") - text.count("}")
            if reg_depth <= 0:
                in_reg = False
        elif reg_indent is not None and reg_indent >= 0 and (s == "" or COMMENT.match(text) or indent(text) >= reg_indent):
            cat = "exec:registered" if not (s == "" or COMMENT.match(text)) else "comment"
        elif s == "" or COMMENT.match(text):
            cat = "comment"
            if tagged_here:
                reg_indent = -1   # the next code line fixes the indentation of the registered block
        elif re.match(r"^\s*(pub\s+)?(open\s+|closed\s+|uninterp\s+)?(spec|proof)\s+fn\b", text) or re.match(r"^\s*pub\s+(broadcast\s+)?proof\s+fn\b", text) or re.match(r"^\s*pub\s+assume_specification", text):
            cat = "ghost:item"
            item_depth = text.count("{") - text.count("}")
            in_item = not (item_depth <= 0 and "}" in text and "{" in text)
            if "{" not in text:
                item_depth = 0
                in_item = True
        elif GHOST_START.match(text):
            if s.startswith("proof"):
                cat = "ghost:proof"
                depth = text.count("{") - text.count("}")
                in_proof = depth > 0
            else:
                cat = "ghost:assert"
                d = text.count("{") - text.count("}")
                if d > 0:
                    in_proof = True
                    depth = d
        elif CONTRACT_KW.match(text):
            cat = "ghost:contract"
            in_contract = not (s.endswith("{"))
        elif in_contract:
            cat = "ghost:contract"
            if s.startswith("{") or s == "}":
                in_contract = False
                cat = "punct"
        elif re.match(r"^\s*let\s+ghost\b", text) or re.match(r"^\s*ghost\s", text) or re.match(r"^\s*tracked\s", text) \
                or re.match(r"^\s*[\w.]+\s*=\s*Ghost\(", text) or re.match(r"^\s*\w+:\s*Ghost\(", text) or "Ghost<" in text \
                or re.search(r"\bGhostState\b", text):   # [O4] openraft's ghost-state wrapper (all its fields are Ghost)
            cat = "ghost:let"
            d = (text.count("{") - text.count("}")) + (text.count("(") - text.count(")"))
            if d > 0:
                in_proof = True
                depth = d
        elif re.match(r"^\s*#!?\[verifier", text):
            cat = "ghost:attr"
        elif GHOST_CALL.match(text):
            cat = "ghost:call"
            d = text.count("(") - text.count(")") + text.count("{") - text.count("}")
            if d > 0:
                in_proof = True
                depth = d
        elif tagged_here or tagged_above:
            cat = "exec:registered"
            reg_depth = text.count("{") - text.count("}")
            in_reg = reg_depth > 0
            if not in_reg and reg_indent == -1:
                reg_indent = indent(text)
        elif STRUCT_OK.match(text):
            cat = "punct"
        elif strip_named_return(text) in {strip_named_return(t) for t in minus_texts}:
            cat = "signature:named-return"
        elif strip_ghost_args(text) in minus_noghost or re.sub(r"^\s*let\s+\w+\s*=\s*", "", strip_ghost_args(text)) in {re.sub(r"^\s*let\s+\w+\s*=\s*", "", t) for t in minus_noghost}:
            cat = "ghost:args"
        elif s.startswith("&&&") or s.startswith("|||") or s.startswith("==>") or s.startswith("||") or (s.endswith(",") and SPEC_SYNTAX.search(text) and not s.startswith("let ") and not s.startswith("if ")):
            cat = "ghost:contract"
        elif "Ghost(" in text and re.sub(r"Ghost\([^()]*(\([^()]*\))*[^()]*\)", "", text).strip() in ("", ",", ")", "),", "{", "}", ");"):
            cat = "ghost:let"
        else:
            cat = "exec:UNREGISTERED"
        if reg_indent == -1 and cat == "exec:registered":
            reg_indent = indent(text)
        recent_plus.append(text)
        out.append((kind, text, cat))
    if state is not None:
        state["reg_indent"] = reg_indent
        state["recent_plus"] = recent_plus[-8:]
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", default=None)
    ap.add_argument("--port", default="raftrs", choices=("raftrs", "openraft"))
    ap.add_argument("--stats", action="store_true")
    ap.add_argument("--show", default="UNREGISTERED", help="which categories to print (substring), or 'none'")
    ap.add_argument("--breakdown", action="store_true", help="split the ghost lines into recording / contract / proof (audit §10)")
    # [T2-4h] another port: its path, its own (hand-written) files by basename, and its own directories by path substring
    ap.add_argument("--path", default=PATH, help="the port's directory (default: the raft-rs port)")
    ap.add_argument("--own", default="", help="extra port-own basenames, comma-separated (outside the only-add-proof rule)")
    ap.add_argument("--own-dirs", default="", help="port-own directories, comma-separated path substrings (e.g. surface/,shims/)")
    args = ap.parse_args()
    global REGISTER
    path = args.path  # [T2-4h] another port by --path, --own, --own-dirs (as raft-rs: base names, the whole-file rows)
    own_dirs, own_files = (), set()
    extra_own = {x for x in args.own.split(",") if x}
    extra_dirs = tuple(x for x in args.own_dirs.split(",") if x)
    if args.port == "openraft":
        path = OPENRAFT["path"]
        own_dirs, own_files = OPENRAFT["own_dirs"], OPENRAFT["own_files"]
        REGISTER = OPENRAFT["register"]
        args.base = args.base or OPENRAFT["base"]
    args.base = args.base or BASE

    def port_own(fname):
        if args.port == "raftrs":
            base = fname.split("/")[-1]
            return base in PORT_OWN or base in extra_own or any(d in fname for d in extra_dirs)
        return fname in own_files or fname.startswith(own_dirs) or "/tests/" in fname or fname.endswith("_test.rs")

    diff = subprocess.run(["git", "diff", "-U2", args.base, "--", path], capture_output=True, text=True, check=True).stdout
    counts = Counter()
    per_file = {}
    flagged = []
    own = Counter()
    region_cache = {}
    file_state = {}
    for fname, lines in hunks(diff):
        base = fname.split("/")[-1]
        if not fname.endswith(".rs"):  # [A16] surface/trusted.txt and the schemas: no code
            continue
        if port_own(fname):
            own[fname] += sum(1 for k, _, _ in lines if k == "+")
            continue
        if args.port == "raftrs" and base in WHOLE_FILE_T:
            n = sum(1 for k, _, _ in lines if k != " ")
            counts[f"exec:whole-file-{WHOLE_FILE_T[base]}"] += n
            per_file.setdefault(fname, Counter())[f"exec:whole-file-{WHOLE_FILE_T[base]}"] += n
            continue
        regions = region_cache.setdefault(fname, ghost_regions(fname))
        st = file_state.setdefault(fname, {})
        for kind, text, cat in classify_hunk(lines, regions, st):
            counts[cat] += 1
            per_file.setdefault(fname, Counter())[cat] += 1
            if "UNREGISTERED" in cat:
                flagged.append((fname, kind, text))
    if args.breakdown:
        # every added ghost line of the raft-rs modules, by what it does
        rec = con = prf = 0
        for fname, lines in hunks(diff):
            base = fname.split("/")[-1]
            if port_own(fname) or (args.port == "raftrs" and base in WHOLE_FILE_T):
                continue
            regions = region_cache.setdefault(fname, ghost_regions(fname))
            for kind, text, cat in classify_hunk(lines, regions, {}):
                if kind != "+" or not cat.startswith("ghost"):
                    continue
                t = text.strip()
                if GHOST_CALL.match(text) and not re.match(r"^\s*(self\.|Self::)?lemma_", text) and "::lemma_" not in text:
                    rec += 1
                elif re.match(r"^(let\s+ghost|ghost\s|tracked\s|[\w.]+\s*=\s*Ghost\(|\w+:\s*Ghost)", t) or "Ghost(" in t and not t.startswith("assert") or "Ghost<" in t:
                    rec += 1
                elif CONTRACT_KW.match(text) or t.startswith("&&&") or t.startswith("|||") or t.startswith("==>") or (t.endswith(",") and not t.startswith("assert") and "(" not in t.split("==>")[0] and ("old(" in t or "@" in t or "==" in t)):
                    con += 1
                elif cat == "ghost:region" and (t.endswith(",") or t.endswith("==>") or t.startswith("&&")) and not t.startswith("assert") and "by {" not in t and not t.startswith("let ") and not t.startswith("if ") and not t.startswith("}"):
                    con += 1
                else:
                    prf += 1
        print(f"recording (ghost writes, Ghost(..) args, ghost lets): {rec}")
        print(f"contracts (requires / ensures / invariant lines): {con}")
        print(f"proof (proof blocks, asserts, lemma calls): {prf}")
    if args.stats:
        print("category, lines")
        for cat, n in sorted(counts.items()):
            print(f"{cat}, {n}")
        ghost = sum(n for c, n in counts.items() if c.startswith("ghost:"))
        exec_reg = counts.get("exec:registered", 0)
        print(f"\nghost lines added: {ghost}")
        print(f"registered exec rewrites: {exec_reg}")
        print(f"comment/blank lines added: {counts.get('comment', 0)}")
        print("\nport-own files (additions, outside the rule): " + ", ".join(f"{f.split('/')[-1]} +{n}" for f, n in sorted(own.items())))
        print("\nper file (ghost / exec-registered / unregistered):")
        for f, c in sorted(per_file.items()):
            g = sum(n for k, n in c.items() if k.startswith("ghost:"))
            u = sum(n for k, n in c.items() if "UNREGISTERED" in k)
            print(f"  {f}: {g} / {c.get('exec:registered', 0)} / {u}")
    if flagged and args.show != "none":
        print(f"\n{len(flagged)} unregistered executable change(s):")
        for f, k, t in flagged:
            print(f"  {f}: {k}{t.rstrip()}")
    n_bad = len(flagged)
    if not args.stats:
        print(f"diff-2 lint against {args.base}: {n_bad} unregistered executable change(s)")
    sys.exit(1 if n_bad else 0)


if __name__ == "__main__":
    main()
