#!/usr/bin/env python3
"""Group RawNode member chains (from chains.py) into API items; print a Markdown table.
Usage: group_chains.py CHAINS_TSV PREFIX_TO_STRIP [EXTRA_TSV...]
EXTRA_TSV rows have the same format (file line chain write ctx) and are added as-is
(used for hand-collected alias sites such as `let raft = &mut self.raft_group.raft;`).
"""
import collections
import sys

MUTATORS = {
    'become_follower()', 'set_check_quorum()', 'adjust_max_inflight_msgs()',
    'assign_commit_groups()', 'clear_commit_group()', 'enable_group_commit()',
    'set_max_apply_unpersisted_log_limit()', 'ping()', 'maybe_free_inflight_buffers()',
    'release_entry_buffer()', 'commit_to()', 'maybe_append()', 'push()',
}

rows = []
for path in [sys.argv[1]] + sys.argv[3:]:
    for line in open(path):
        f, ln, chain, write, ctx = (line.rstrip('\n').split('\t') + [''] * 5)[:5]
        rows.append((f.replace(sys.argv[2], ''), int(ln), chain, write))

groups = collections.defaultdict(list)
for f, ln, chain, write in rows:
    c = chain.split('.')
    if c[0] != 'raft':
        key = ('RawNode', c[0])
        if c[0] in ('store()', 'mut_store()'):
            key = ('RawNode', c[0] + ' (returns the Storage impl)')
        mut = c[0] not in ('store()', 'status()', 'has_ready()', 'snap()')
        kind = 'call'
    else:
        rest = c[1:]
        if rest and rest[0] == 'r':
            rest = rest[1:]
            explicit_r = True
        else:
            explicit_r = False
        if not rest:
            groups[('Raft', '(whole `raft` borrowed: see alias rows)')].append((f, ln, ''))
            continue
        if rest[0] == 'raft_log':
            if len(rest) > 1 and rest[1] == 'unstable':
                key = ('RaftLog.unstable', '.'.join(rest[2:3]))
            else:
                key = ('RaftLog', rest[1] if len(rest) > 1 else '')
        elif rest[0] in ('prs()', 'mut_prs()'):
            key = ('ProgressTracker via ' + rest[0], rest[1] if len(rest) > 1 else '(handle bound to a local)')
        elif rest[0] == 'lead_transferee':
            key = ('Raft', 'lead_transferee')
        elif rest[0] == 'msgs':
            key = ('Raft', 'msgs.push()')
        elif rest[0] == 'read_only':
            key = ('Raft', 'read_only.' + (rest[1] if len(rest) > 1 else ''))
        else:
            key = ('Raft' + (' (.r)' if explicit_r else ''), rest[0])
        last = chain.split('.')[-1]
        kind = 'WRITE' if write == '=' else ('mut-call' if any(x in MUTATORS for x in chain.split('.')) else 'read')
    groups[key].append((f, ln, kind))

print('| Object | Member | Sites | Kind | Examples (file:line) |')
print('|---|---|---:|---|---|')
for key in sorted(groups, key=lambda k: (k[0], -len(groups[k]))):
    lst = groups[key]
    kinds = sorted(set(k for _, _, k in lst if k))
    ex = ', '.join(f'`{f}:{ln}`' for f, ln, _ in sorted(lst)[:3])
    print(f'| {key[0]} | `{key[1]}` | {len(lst)} | {"/".join(kinds)} | {ex} |')
print()
print(f'Total chains: {len(rows)}')
