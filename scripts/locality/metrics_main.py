#!/usr/bin/env python3
"""Locality metrics for the goal sets of the main crate (see README.md).

Usage: metrics_main.py funcs.json out.json   (funcs.json from parse_vir.py)

Goal sets: the raft-rs port (ghost log), the transpiled Raft (direct
refinement, one function per action), the simple log-based Raft of
ghost_log_exp.rs and the RSL implementation (direct, IronFleet style).
Prints the summary per set and writes the per-goal rows.
"""
import json
import sys
from analyze import load, run

by = load(sys.argv[1])
out = sys.argv[2]

# raft-rs modules that belong to the proof glue rather than to the port's code
GLUE = {'coupling', 'certs', 'outputs', 'compose_bridge', 'alpha', 'rankidx', 'surface'}


def layer(f):
    m = f['module'] or ''
    parts = m.split('::')
    if m.startswith('lib::ports::raftrs'):
        return 'glue' if len(parts) > 3 and parts[3] in GLUE else 'port'
    if m.startswith('lib::protocol::Raft::ghost_log'):
        return 'log'
    if m.startswith('lib::protocol::Raft'):
        return 'spec'
    if m.startswith('lib::generated::Raft'):
        return 'gen'
    if m.startswith('lib::implementation::Raft'):
        return 'impl'
    if m.startswith(('lib::protocol::RSL',)):
        return 'spec'
    if m.startswith(('lib::implementation::RSL', 'lib::generated::RSL')):
        return 'impl'
    if m.startswith(('lib::common', 'lib::verus_extra', 'lib::implementation::common')):
        return 'common'
    return 'other'


res = {}
for label, pred in (
    ('raft-rs port (log)', lambda f: (f['module'] or '').startswith('lib::ports::raftrs') and layer(f) == 'port'),
    ('generated Raft (direct)', lambda f: (f['module'] or '').startswith('lib::generated::Raft')),
    ('simple Raft impl (log, ghost_log_exp)', lambda f: (f['module'] or '').startswith('lib::implementation::Raft::ghost_log')),
    ('RSL impl+generated (direct, IronFleet-style)', lambda f: (f['module'] or '').startswith(('lib::implementation::RSL', 'lib::generated::RSL'))),
):
    rows, fan1, fan2, goals = run(by, pred, layer, label)
    res[label] = {'rows': rows, 'fan1': fan1.most_common(), 'fan2': fan2.most_common(), 'n': len(goals)}
json.dump(res, open(out, 'w'))
