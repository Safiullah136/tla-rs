#!/usr/bin/env python3
"""Retention of the Qdrant port (the paper's figure, docs/ghost-log/paper/numbers/README.md §5): compare each ported
file with the part of its original that the port carries. Same rule as scripts/port_diff_smoltcp.py: a carried line
counts as verbatim when it appears unchanged and in order in the port (a difflib match); `verbatim%` is
1 - removed / carried, over all lines, blank ones included, as smoltcp's. Lines the port adds (specifications,
proofs, ghost code, comments) do not lower the share.

What is carried (the original is third_party/qdrant at the pin of third_party/qdrant.lock):
- CORE: the consensus state machine, `lib/storage/src/content_manager/consensus_state_machine/`, five files whole,
  without the declaration of the test module (`tests/` is not ported; it runs against the port in the fork, QD7) and
  without the four functions the port does not carry (NOT_CARRIED): `NodeContext::from_storage_config`, which reads
  the node's `StorageConfig` and stays with the host (QT11); `Action::collection`, which nothing in the port calls;
  and `NodeContext::collection_config` and `CollectionConfigDiff::apply`, whose bodies are trusted stand-ins over
  opaque configuration types (QT6). The `staging` actions are carried and count as removed (QT5, feature resolution,
  as in smoltcp).
- HOST: the host functions whose bodies the port carries (host.md §2, §3), each with the doc comments and attributes
  right above it. Not carried: the functions whose bodies stay with the host and that the port gives only a contract
  (`read_cluster_state`, `notify_operation`, the action applier, the debug-build validation, the WAL and state-file
  I/O, `operation_of_entry`, `apply_conf_change_entry`); the configuration-change path (R1) and the tests.
- `apply_alias_actions`, which the planner and the host share (`csm/aliases.rs`).
Not measured: `deps.rs` and `ops.rs`, the types and methods copied piecemeal from Qdrant's other files and crates
(port-audit.md §2: a scripted comparison finds them verbatim except two recorded changes).

  scripts/port_diff_qdrant.py                    # per-file table
  scripts/port_diff_qdrant.py csm/state/plan.rs  # unified diff for one ported file
"""
import difflib, os, re, sys

H = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(H)
ORIG = os.path.join(ROOT, 'third_party/qdrant/lib/storage/src/content_manager')
PORT = os.path.join(ROOT, 'src/ports/qdrant')
CSM = 'consensus_state_machine/'

CORE = [(CSM + f, 'csm/' + f) for f in ('mod.rs', 'action.rs', 'state/mod.rs', 'state/apply.rs', 'state/plan.rs')]
# (original, port, items): an item is `fn NAME`, `struct NAME` or `impl NAME`, unique in its original file
HOST = [
    ('consensus_manager/state_machine.rs', 'host/state_machine.rs',
     ['fn apply_with_state_machine', 'fn plan_operation', 'fn prepare_state_machine', 'fn finish_state_machine',
      'fn invalidate_state_machine', 'fn should_check_state_machine', 'struct CachedStateMachine',
      'impl CachedStateMachine', 'fn resync_collections']),
    ('consensus_manager.rs', 'host/entry.rs', ['fn apply_entries', 'fn apply_entries_impl', 'fn apply_normal_entry']),
    ('consensus/entry_queue.rs', 'host/entry_queue.rs',
     ['struct EntryApplyProgressQueue', 'fn new', 'fn current', 'fn applied']),
    ('toc/collection_meta_ops.rs', 'csm/aliases.rs', ['fn apply_alias_actions']),
]
NOT_CARRIED = {CSM + 'mod.rs': ['fn from_storage_config', 'fn collection_config'],
               CSM + 'action.rs': ['fn collection', 'fn apply']}


def item_range(lines, item):
    """[first, last] (0-based) of an item: its header line, the doc comments and attributes right above, to the
    matching close brace (or the `;` of a tuple struct)."""
    kw, name = item.split()
    pat = re.compile(r'^\s*(pub(\([^)]*\))?\s+)?' + (r'(async\s+)?fn\s+' if kw == 'fn' else kw + r'(<[^>]*>)?\s+') +
                     re.escape(name) + r'\b')
    hits = [i for i, l in enumerate(lines) if pat.match(l)]
    if len(hits) != 1:
        raise SystemExit(f'{item}: {len(hits)} matches')
    i = hits[0]
    a = i
    while a > 0 and re.match(r'^\s*(///|#\[)', lines[a - 1]):
        a -= 1
    d = 0; seen = False
    for j in range(i, len(lines)):
        code = re.sub(r'//.*', '', lines[j])
        for ch in code:
            if ch == '{': d += 1; seen = True
            elif ch == '}': d -= 1
        if (seen and d == 0) or (not seen and code.rstrip().endswith(';')):
            return a, j
    raise SystemExit(f'{item}: no end')


def port_lines(dst):
    lines = open(os.path.join(PORT, dst)).read().split('\n')
    while lines and (lines[0].startswith('//!') or lines[0] == ''):
        lines.pop(0)
    while lines and lines[-1] == '':
        lines.pop()
    return lines


def carried(src):
    lines = open(os.path.join(ORIG, src)).read().rstrip('\n').split('\n')
    for s, d in CORE:
        if s == src:
            drop = set()
            for it in NOT_CARRIED.get(src, []):
                a, b = item_range(lines, it); drop |= set(range(a, b + 1))
            lines = [l for i, l in enumerate(lines) if i not in drop]
            out, skip = [], False
            for l in lines:
                if l.strip() == '#[cfg(test)]':
                    skip = True; continue
                if skip:
                    skip = False
                    if re.match(r'^\s*(pub(\([^)]*\))?\s+)?mod\s+tests\s*;', l): continue
                out.append(l)
            return out
    for s, d, items in HOST:
        if s == src:
            port = port_lines(d)
            rs = [item_range(lines, it) for it in items]
            # carried items in the order the port has them (moving a function changes no code)
            def where(it):
                kw, name = it.split()
                for k, l in enumerate(port):
                    if re.search(r'\b' + kw + r'\s+' + re.escape(name) + r'\b', l): return k
                return len(port)
            order = sorted(range(len(items)), key=lambda k: where(items[k]))
            out = []
            for k in order:
                a, b = rs[k]; out += lines[a:b + 1]
            return out
    raise KeyError(src)


def port_of(src):
    for s, d in CORE:
        if s == src: return d
    for s, d, _ in HOST:
        if s == src: return d


def stats(src):
    orig, port = carried(src), port_lines(port_of(src))
    sm = difflib.SequenceMatcher(a=orig, b=port, autojunk=False)
    same = sum(b.size for b in sm.get_matching_blocks())
    return len(orig), len(port), len(port) - same, len(orig) - same


SRCS = [s for s, _ in CORE] + [s for s, _, _ in HOST]
if len(sys.argv) > 1:
    dst = sys.argv[1]
    src = next(s for s in SRCS if port_of(s) == dst)
    sys.stdout.writelines(difflib.unified_diff([l + '\n' for l in carried(src)], [l + '\n' for l in port_lines(dst)],
                                               'orig/' + src, 'port/' + dst))
    sys.exit(0)
print(f"{'port file':26} {'original':40} {'carried':>8} {'port':>6} {'added':>6} {'removed':>8} {'verbatim%':>9}")
tc = tr = cc = cr = 0
for src in SRCS:
    c, p, a, r = stats(src)
    tc += c; tr += r
    if src in dict(CORE): cc += c; cr += r
    print(f"{port_of(src):26} {src:40} {c:8} {p:6} {a:6} {r:8} {100 * (1 - r / c):8.1f}%")
print(f"{'core (the five CSM files)':67} {cc:8} {'':6} {'':6} {cr:8} {100 * (1 - cr / cc):8.1f}%")
nc = 0
for f, its in NOT_CARRIED.items():
    ls = open(os.path.join(ORIG, f)).read().split('\n')
    for it in its:
        a, b = item_range(ls, it); nc += b - a + 1
print(f"{'not carried (NOT_CARRIED)':67} {nc:8}")
print(f"{'total':67} {tc:8} {'':6} {'':6} {tr:8} {100 * (1 - tr / tc):8.1f}%")
