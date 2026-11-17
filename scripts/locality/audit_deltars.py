"""Audit LoC for delta-rs under docs/ghost-log/paper/numbers/README.md section 7: IOMatch, LogRefines and the theorem's
statement. The gate conditions are not in Audit, and are reported as rows (README section 6), not in SLOC.
Run from the root of a tree holding the delta-rs port (e.g. `git archive <rev> src`), with `audit_index.py` and
`paper_table.py` (with its delta-rs entry) of `paper-numbers` next to this file."""
import re, sys, glob, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_index as IT
C = IT

PORT = 'src/ports/deltars/'
INST = ['src/protocol/Delta/ghost_log.rs', 'src/protocol/Delta/compose.rs']
SPECF = ['src/protocol/Delta/' + f for f in ('model.rs', 'mod.rs', 'safety.rs', 'live.rs', 'content.rs')]
LIB = sorted(glob.glob('src/protocol/ghost_log_*.rs'))
files = sorted(glob.glob(PORT + '**/*.rs', recursive=True)) + INST
allit, lexed = C.load(files)
spec_names = {it['name'] for f in SPECF + LIB for it in IT.index(f)[0]}
own = lambda f: f.startswith(PORT) or f in INST
# Not read (README section 7):
# - the guarantee a put carries and the transaction it is about (`lands`, `landed`, `TxnIn`, `txn_in_of`): the
#   writers prove it, the writer's certification (`lemma_guar`) needs it, so the verifier checks it from both sides;
# - the premises' definitions, gate conditions (section 6): the end-to-end theorem's premises (`d_exec_pre`: the
#   store's contract `store_ok`, the writers' runs `w_run_ok`, the network `net_ok`, fresh ids and files `dcfg_ok`),
#   the commit strategy (`gate_ok`), the operations' contract (`prepared`, `views_eq`);
# - the witnesses the theorem's conclusions are about (`run_of`, `run_state`, `mid_state`, `glog`, `version_segs`,
#   `txns_at`): the conclusions hold of them whatever they are (`is_run`, `log_inv`, `is_behavior`, and the replay and
#   the run's last state pinned to the store's log), so the verifier checks their definitions.
STOP = {'lands', 'landed', 'TxnIn', 'txn_in_of', 'txn_in', 'd_exec_pre', 'store_ok', 'w_run_ok', 'net_ok', 'dcfg_ok', 'adds_fresh', 'gate_ok', 'prepared',
        'views_eq', 'run_of', 'run_state', 'mid_state', 'glog', 'version_segs', 'txns_at'} | spec_names
GHOST_TYPES = {'StoreView', 'WriterRun'}


def pick(name, owner=None, kind=None):
    r = [it for it in allit if it['name'] == name and (owner is None or it['owner'] == owner) and (kind is None or it['kind'] == kind)]
    assert r, name
    return r


def defs(roots):
    out = []
    for it in C.closure(allit, roots, STOP, own):
        if it['kind'] in ('struct', 'enum', 'type') and not (it['file'] in INST or it['name'] in GHOST_TYPES):
            continue
        if it['kind'] not in ('spec', 'struct', 'enum', 'type'):
            continue
        out.append(it)
    return out


counted = set()


def lines_of(it, which='all'):
    if which == 'sig+contract':
        L = lexed[it['file']][0]
        hi = it['body'] if it['body'] is not None else it['end']
        out = [(it['file'], j) for j in range(it['start'], hi) if L[j].strip()]
        if it['body'] is not None and L[hi].strip() not in ('{', ''):
            out.append((it['file'], hi))
        return out
    return [(it['file'], j) for j in it['lines']]


def take(entries):
    n = 0
    for e in entries:
        if e not in counted:
            counted.add(e)
            n += 1
    return n


def where(it):
    return f"{it['file'].split('src/')[1]}:{it['start'] + 1}"


report = {}

# --- LogRefines: the instance's interface naming the spec (`DeltaP::init_ok`, `DeltaP::next`), and the run's
# definition (`is_run`: init, then `next` between consecutive states). Not counted, because the verifier checks
# them: `init`, `apply`, `enabled`, `action_holds` (`lemma_init_ok`, `lemma_action_next`, the log's certification);
# the instance's types (`Field`, `Value`, `Label`: the associated types the interface's signatures fix).
lr_roots = [it for it in allit if it['owner'] == 'DeltaP' and it['kind'] == 'spec' and it['name'] in ('init_ok', 'next')]
assert len(lr_roots) == 2
lr_roots += pick('is_run')
rows = []
for it in sorted(defs(lr_roots), key=lambda x: (x['file'], x['start'])):
    if it['kind'] in ('struct', 'enum', 'type'):
        continue
    rows.append((it['name'], where(it), take(lines_of(it))))
report['LogRefines'] = rows

# --- IOMatch. Two channels, the store and the application.
# The store: which spec commit a version's bytes are (`abs_log`, `abs_commit` and what they read: the codec's
# result `decode`, the transaction id `owner`, the views of the actions), and the writer's record of the store
# (`StoreView`: the history it learned, its puts) with what the record says (`puts_ok`, `put_lost`, `puts_lost`,
# `mine_at`, `absent`).
# The application: what a writer reports (`report_of`, `definitive`, `version_spec`), and the writer's run as the
# composition reads it (`WriterRun`, `writer_ok`).
IO = ['abs_log', 'abs_commit', 'owner', 'StoreView', 'puts_ok', 'put_lost', 'puts_lost', 'mine_at', 'absent',
      'report_of', 'definitive', 'WriterRun', 'writer_ok']
io_roots = sum([pick(n) for n in IO], []) + pick('version_spec', 'PostCommit')
rows = []
for it in sorted(defs(io_roots), key=lambda x: (x['file'], x['start'])):
    k = take(lines_of(it))
    if k:
        rows.append((it['name'], where(it), k))
# the IOMatch clauses of the entry point's contract (the writer's guarantee, `lands_at`, is not IOMatch)
IOPAT = re.compile(r'puts_ok|put_lost|puts_lost|writer_ok|mine_at|absent\(final|version_spec|final\(sv\)\.me')
# (`pub async fn`: audit_index's item pattern has no `async`, so the contract is found here)
bf = PORT + 'kernel/transaction/mod.rs'
L = lexed[bf][0]
hd = next(j for j, l in enumerate(L) if re.search(r'\basync fn into_future_body\b', l))
start = next(j for j in range(hd, len(L)) if L[j].strip().startswith('ensures'))
stop = next(j for j in range(start, len(L)) if L[j].strip() == '{')
clauses = [(bf, j) for j in range(start + 1, stop) if L[j].strip() and IOPAT.search(L[j]) and "lands_at" not in L[j]]
rows.append(('contract of into_future_body: IOMatch clauses', f"ports/deltars/kernel/transaction/mod.rs:{hd + 1}", take(clauses)))
report['IOMatch'] = rows

# --- The top-level theorem: its statement (signature and contract).
rows = []
# [DL7] the end-to-end theorem (`coupling/dist_bridge.rs`); until 2026-11-17 `theorem_store`
it = pick('theorem_exec_delta')[0]
rows.append(('theorem_exec_delta (signature and contract)', where(it), take(lines_of(it, 'sig+contract'))))
report["The theorem's statement"] = rows

tot = 0
for name in ['LogRefines', 'IOMatch', "The theorem's statement"]:
    rows = report[name]
    s = sum(r[2] for r in rows)
    tot += s
    print(f"\n## {name}: {s}")
    for r in rows:
        if r[2]:
            print(f"  {r[2]:4}  {r[0]}  [{r[1]}]")
print(f"\nAUDIT TOTAL {tot}")
