#!/usr/bin/env python3
"""[A14] The locality of the protocol-level contracts of the raft-rs port.

A protocol-level contract is a goal of metrics_main.py's 'raft-rs port (log)' set that has a contract
and whose M1 closure touches the log or the glue; the inner ones are those outside `raw_node.rs`, the
entry points. The generated typed writers (`ghost_fields_gen.rs`) are left out, so the set is the same
125 functions as the 2026-10-12 baseline. Prints, over each set, the median M1-full, M1-visible and
M2-closure, and the spec and log definitions visible behind a contract (closure that stops at opaque
spec functions).

usage: protocol_level.py OUT/funcs.json OUT/metrics.json
"""
import json
import statistics as st
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import load, closure, contract  # noqa: E402


def layer(f):
    m = f['module'] or ''
    if m.startswith('lib::protocol::ghost_log_core') or m.startswith('lib::protocol::Raft::ghost_log'):
        return 'log'
    if m.startswith('lib::protocol::Raft'):
        return 'spec'
    return 'other'


def main():
    by = load(sys.argv[1])
    rows = json.load(open(sys.argv[2]))['raft-rs port (log)']['rows']
    prot = [r for r in rows if r['has_contract'] and r['touches_log'] and 'ghost_fields_gen' not in r['module']]
    inner = [r for r in prot if 'raw_node' not in r['module']]
    for label, rs in (('protocol-level contracts', prot), ('inner (not raw_node)', inner)):
        specs, logs = [], []
        for r in rs:
            co = closure(by, contract(by[r['goal']]), True, stop_opaque=True)
            specs.append(sum(1 for q in co if q in by and layer(by[q]) == 'spec'))
            logs.append(sum(1 for q in co if q in by and layer(by[q]) == 'log'))
        med = lambda k: st.median(r[k] for r in rs)
        print(f'{label}: n={len(rs)}')
        print(f"  M1-full median={med('m1_closure')}  M1-visible median={med('m1_closure_opaque_stop')}  "
              f"M2-closure median={med('m2_closure')}")
        print(f'  visible behind a contract: spec definitions median={st.median(specs)} max={max(specs)}; '
              f'log definitions median={st.median(logs)} max={max(logs)}')


if __name__ == '__main__':
    main()
