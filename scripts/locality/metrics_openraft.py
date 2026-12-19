#!/usr/bin/env python3
"""Locality metrics for the openraft port (branch `openraft`; see README.md).

Usage: metrics_openraft.py funcs.json out.json   (funcs.json from parse_vir.py
run on a VIR export of the openraft branch)
"""
import json
import sys
from analyze import load, run

by = load(sys.argv[1])


def layer(f):
    m = f['module'] or ''
    if m.startswith(('lib::ports::openraft::coupling', 'lib::ports::openraft::compose_bridge')):
        return 'glue'
    if m.startswith('lib::ports::openraft'):
        return 'port'
    if m.startswith('lib::protocol::RaftOR::ghost_log'):
        return 'log'
    if m.startswith('lib::protocol::RaftOR'):
        return 'spec'
    if m.startswith(('lib::common', 'lib::verus_extra')):
        return 'common'
    return 'other'


rows, fan1, fan2, goals = run(
    by, lambda f: (f['module'] or '').startswith('lib::ports::openraft') and layer(f) == 'port',
    layer, 'openraft port (log)')
json.dump({'rows': rows, 'fan1': fan1.most_common(), 'n': len(goals)}, open(sys.argv[2], 'w'))
