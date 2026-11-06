#!/usr/bin/env python3
"""A14 H: the ghost log is the node's only history.

Lists every ghost struct field (`Ghost<..>` / `Tracked<..>`) of the raft-rs port and fails on one that is
not in the allowed list. Allowed: the log itself, constants, a component's own model, ghost content
a message carries (docs/ghost-log/raftrs/roadmap.md §3 A14), and IOMatch's I/O record (§3 A19). A value that depends on what the node has
done belongs in the replay of the log, as a spec function, not in a field kept beside it.

usage: ghost_fields_lint.py [--list]
"""
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'src', 'ports', 'raftrs')
ALLOWED = {
    ('raft.rs', 'log'): 'the ghost log',
    ('raft.rs', 'c'): 'constant: the spec constants',
    ('raft.rs', 'universe'): 'constant: the id universe',
    ('raft_log.rs', 'universe'): 'constant: the id universe',
    ('eraftpb.rs', 'prefix'): "message content: the prefix the spec's Snapshot message carries",
    # [A19] IOMatch's I/O record: what crossed the node's API. It is the side IOMatch compares the log with, so it
    # cannot be read from the log's replay (that would make IOMatch true by definition); roadmap §3 A19
    ('raw_node.rs', 'sent'): 'I/O record: the messages handed to the host',
    ('raw_node.rs', 'recvd'): 'I/O record: the messages handed to `step`',
    ('raw_node.rs', 'recv_base'): "I/O record: where this incarnation's log began",
}
FIELD = re.compile(r'^\s*(?:pub(?:\([^)]*\))?\s+)?([a-z_][a-z0-9_]*)\s*:\s*(?:Ghost|Tracked)<', re.M)

found = []
for dirpath, _, files in os.walk(ROOT):
    for fn in sorted(files):
        if not fn.endswith('.rs'):
            continue
        path = os.path.join(dirpath, fn)
        with open(path) as f:
            for m in FIELD.finditer(f.read()):
                found.append((os.path.relpath(path, ROOT), m.group(1)))

bad = [(f, n) for f, n in found if (f, n) not in ALLOWED]
if '--list' in sys.argv:
    for f, n in found:
        print(f'{f}:{n}  {ALLOWED.get((f, n), "NOT ALLOWED")}')
if bad:
    for f, n in bad:
        print(f'ghost field outside the allowed kinds: {f}: {n} (read it from the replay, or allow it here with its kind)')
    sys.exit(1)
print(f'ghost fields: {len(found)}, all allowed')
