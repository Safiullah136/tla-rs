#!/usr/bin/env python3
"""Classify the ghost lines added to the raft-rs port (diff-2) by what they serve.

Usage (from the repository root): python3 scripts/locality/port_refinement_lines.py funcs.json
(funcs.json from parse_vir.py on the same commit)

Each added ghost line of a port module is classified by the definitions it names, resolved through the VIR:
  direct     names a definition of the coupling layer, the ghost log or the spec, or a ghost-log field
  tainted    names a port definition whose spec closure reaches those layers
  ambiguous  names a name that has definitions on both sides
  ordinary   panic freedom, overflow, data-structure contracts: none of the above
  neutral    braces, keywords, comments
The refinement lines (direct + tainted) are then split into recording / contract / proof with the rules of
port_diff2_lint.py --breakdown, and the boilerplate among them is counted.
"""
import collections
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(0, HERE)
import port_diff2_lint as L  # noqa: E402
from analyze import load, closure, crate  # noqa: E402

by = load(sys.argv[1])
GLUE = {'coupling', 'certs', 'outputs', 'compose_bridge', 'alpha', 'rankidx'}


def layer(f):
    m = f['module'] or ''
    p = m.split('::')
    if m.startswith('lib::ports::raftrs'):
        return 'glue' if len(p) > 3 and p[3] in GLUE else 'port'
    if m.startswith('lib::protocol::Raft::ghost_log'):
        return 'log'
    if m.startswith('lib::protocol::Raft'):
        return 'spec'
    return 'other'


kind_of = {}
for p, f in by.items():
    if not crate(p):
        continue
    lay = layer(f)
    if lay in ('glue', 'log', 'spec'):
        kind_of[p] = 'direct'
    elif lay == 'port':
        c = closure(by, {p}, True)
        kind_of[p] = 'tainted' if any(layer(by[q]) in ('glue', 'log', 'spec') for q in c if q in by and q != p) else 'plain'
names = collections.defaultdict(set)
for p, k in kind_of.items():
    names[p.split('::')[-1]].add(k)

GHOST_FIELDS = re.compile(r'\.(log|c)@|\bself\.log\b|\b(votes_g|match_g|next_g|served_g|conf_g)\b|\.durable\b'
                          r'|\.pending\b|\buniverse\b|\bGhostEntry\b|\bActionLabel\b|\bL[A-Z]\w+')
WORD = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
STRUCT = re.compile(r'^[\s{}();,]*$|^\s*(proof\s*\{|\}\s*else\s*\{|else\s*\{|\}|\{|requires|ensures|invariant'
                    r'|decreases|by\s*\{|assert\s+forall)\s*[{(]?\s*$')
BOILER_CONTRACT = re.compile(r'\b(inv|inv_mid\w*|inv_sans\w*|gate\w*|log_inv|log_wf|routed|fully_closed|no_open_writes'
                             r'|wire_ok)\b|\.c@|\.log@ ==|universe')
MECH_PROOF = re.compile(r'lemma_(log_grows|wire_ok|certs?_|comps?_recorded|ins_only|seg_dsts|seg_sends|read_outs|emit'
                        r'|frame|boundaries|closed|frontier|init_replay|after_send|inv_mid_split)'
                        r'|assert\((self|pre|old\(self\))\.(inv|inv_mid\w*|wire_ok|gate\w*|certs_ok|coupled)\(\)\)')

diff = subprocess.run(['git', 'diff', '-U2', L.BASE, '--', L.PATH], capture_output=True, text=True, check=True).stdout
cls = collections.Counter()
role = collections.Counter()
boiler = mech = 0
for fname, lines in L.hunks(diff):
    base = fname.split('/')[-1]
    if base in L.PORT_OWN or base in L.WHOLE_FILE_T or base in ('certs.rs', 'rankidx.rs'):
        continue
    regions = L.ghost_regions(fname)
    for kind, text, cat in L.classify_hunk(lines, regions, {}):
        if kind != '+' or not cat.startswith('ghost'):
            continue
        t = text.strip()
        if STRUCT.match(t) or t.startswith('//'):
            c = 'neutral'
        else:
            code = t.split('//')[0]
            ws = set(WORD.findall(code))
            if GHOST_FIELDS.search(code) or any(names.get(w) == {'direct'} for w in ws):
                c = 'direct'
            elif any(names.get(w) and names[w] <= {'direct', 'tainted'} for w in ws):
                c = 'tainted'
            elif any('direct' in names.get(w, ()) or 'tainted' in names.get(w, ()) for w in ws):
                c = 'ambiguous'
            else:
                c = 'ordinary'
        cls[c] += 1
        if c not in ('direct', 'tainted'):
            continue
        if L.GHOST_CALL.match(text) and not re.match(r"^\s*(self\.|Self::)?lemma_", text) and "::lemma_" not in text:
            r = 'recording'
        elif (re.match(r"^(let\s+ghost|ghost\s|tracked\s|[\w.]+\s*=\s*Ghost\(|\w+:\s*Ghost)", t)
              or "Ghost(" in t and not t.startswith("assert") or "Ghost<" in t):
            r = 'recording'
        elif (L.CONTRACT_KW.match(text) or t.startswith(("&&&", "|||", "==>"))
              or (t.endswith(",") and not t.startswith("assert") and "(" not in t.split("==>")[0]
                  and ("old(" in t or "@" in t or "==" in t))
              or ((t.endswith(",") or t.endswith("==>") or t.startswith("&&")) and not t.startswith("assert")
                  and "by {" not in t and not t.startswith(("let ", "if ", "}")))):
            r = 'contract'
            boiler += bool(BOILER_CONTRACT.search(t))
        else:
            r = 'proof'
            mech += bool(MECH_PROOF.search(t))
        role[r] += 1
print('ghost lines by class:', dict(cls), 'total', sum(cls.values()))
print('refinement lines (direct + tainted) by role:', dict(role))
print(f'  boilerplate contract lines: {boiler} of {role["contract"]}')
print(f'  mechanical proof lines (bookkeeping lemma calls, invariant re-asserts): {mech} of {role["proof"]}')
