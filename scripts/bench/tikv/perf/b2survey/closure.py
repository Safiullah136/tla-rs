#!/usr/bin/env python3
"""Workspace-crate closure of tikv-server over normal (non-dev) dependencies.
Usage: closure.py TIKV_ROOT
"""
import os
import re
import sys
import tomllib

ROOT = sys.argv[1]
crates = {}  # name -> dir
for d, dirs, files in os.walk(ROOT):
    rel = os.path.relpath(d, ROOT)
    if any(p in ('target', '.git', 'fuzz') for p in rel.split(os.sep)):
        dirs[:] = []
        continue
    if 'Cargo.toml' in files:
        with open(os.path.join(d, 'Cargo.toml'), 'rb') as fh:
            try:
                t = tomllib.load(fh)
            except Exception as e:
                print('parse error', d, e, file=sys.stderr)
                continue
        if 'package' in t:
            crates[t['package']['name']] = (d, t)


def deps(t):
    out = {}
    for sec in ('dependencies', 'build-dependencies'):
        for k, v in t.get(sec, {}).items():
            name = v.get('package', k) if isinstance(v, dict) else k
            opt = isinstance(v, dict) and v.get('optional', False)
            out[name] = opt
    for tk, tv in t.get('target', {}).items():
        for k, v in tv.get('dependencies', {}).items():
            name = v.get('package', k) if isinstance(v, dict) else k
            out[name] = isinstance(v, dict) and v.get('optional', False)
    return out


seen = {}
stack = [('tikv-server', 'root')]
while stack:
    n, via = stack.pop()
    if n in seen or n not in crates:
        continue
    seen[n] = via
    for dn, opt in deps(crates[n][1]).items():
        if dn in crates and dn not in seen:
            stack.append((dn, n + (' (optional)' if opt else '')))

uses_raft = {}
for n, (d, t) in crates.items():
    ds = deps(t)
    dev = set(t.get('dev-dependencies', {}).keys())
    r = [x for x in ('raft', 'raft-proto') if x in ds]
    rd = [x for x in ('raft', 'raft-proto') if x in dev and x not in ds]
    if r or rd:
        uses_raft[n] = (os.path.relpath(d, ROOT), r, rd)

for n in sorted(uses_raft):
    rel, r, rd = uses_raft[n]
    print(f"{n}\t{rel}\tdeps={','.join(r) or '-'}\tdev-only={','.join(rd) or '-'}\tin-tikv-server={'yes via ' + seen[n] if n in seen else 'no'}")
print('closure size', len(seen))
