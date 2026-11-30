#!/usr/bin/env python3
"""[A26-5] The channel table of the raft-rs port: every position at which something crosses between the node and
the outside is classified, and the table is checked against the code.

The positions are: every parameter and the return value of every public function of `Node` (src/ports/raftrs/node.rs,
what a host can call); every public accessor of `Ready` and `LightReady` (what the host reads off what it was handed);
every executable method of the `Storage` trait (what the node reads from the host's store).

Each position has one kind:
  record:<field>   what crosses is on the I/O record `RawNode.<field>`, bound to the ghost log by that record's IOMatch
  contract         bound by a pre- or postcondition of the function (no record)
  query            a projection of the replayed specification state (postcondition `r == pi(replay(log))`)
  config           a constructor's argument, inside the gate checked there
  status           an error code or a flag: says whether the call did something, carries no protocol data
  ready            the `Ready` / `LightReady` object itself: its fields are classified at their accessors
  proof            a proof function: nothing crosses
  open             crosses, and nothing binds it: listed with the reason, counted in the summary

The lint fails when a public function, an accessor or a trait method is missing from the table, when one's positions
differ from the table's, or when a `record:` names a field `RawNode` does not have. An API change therefore reaches
this table before it reaches the gate.

    scripts/raftrs_channel_lint.py            # check
    scripts/raftrs_channel_lint.py --table    # print the table as Markdown
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NODE = open(os.path.join(ROOT, 'src/ports/raftrs/node.rs')).read()
RAW = open(os.path.join(ROOT, 'src/ports/raftrs/raw_node.rs')).read()
STORAGE = open(os.path.join(ROOT, 'src/ports/raftrs/storage.rs')).read()

R = 'ret'
# function -> {position: (kind, note)}
NODE_TABLE = {
    'new_gated': {'config': ('config', '`config_in_gate`, decided in exec'), 'store': ('contract', 'the storage contract (`Storage::wf`, `synchronous`)'),
                  'logger': ('open', 'the logger: written to, never read back'), R: ('status', 'the node, or the gate\'s refusal')},
    'new_from_store': {'config': ('config', '`config_in_gate_restart`, decided in exec'), 'store': ('contract', '`restart_cert_ok`: the store against the certificate resumed from'),
                       'logger': ('open', 'the logger: written to, never read back'), 'u': ('proof', 'ghost'), 'prev': ('proof', 'ghost'),
                       R: ('status', 'the node, or the gate\'s refusal')},
    'config_in_gate': {'c': ('config', 'the gate itself'), R: ('contract', '`r == config_in_gate_spec(c)`')},
    'config_in_gate_restart': {'c': ('config', 'the gate itself'), R: ('contract', '`r == config_in_gate_restart_spec(c)`')},
    'gated_msg_type': {'t': ('config', 'the gate itself'), R: ('contract', 'the message types outside the gate')},
    'snap_records_check': {R: ('contract', '`r ==> snap_records_ok()`')},
    'persist_records_check': {'rd_number': ('contract', 'compared with the last Ready record'), R: ('contract', '`r ==> persist_records_ok()`')},
    'step': {'m': ('record:recvd', 'a message from a peer'), R: ('status', '')},
    'step_checked': {'m': ('record:recvd', 'a message from a peer'), R: ('status', '')},
    'propose': {'context': ('open', 'carried in the entry; the views read the payload only'), 'data': ('record:requested', 'a proposal\'s payload; its way to `append_entry` is structural (A26-4)'), R: ('status', '')},
    'read_index': {'rctx': ('record:requested', 'a read\'s context; the read path is bound at its outputs (A13)')},
    'tick': {R: ('status', '')},
    'campaign': {R: ('status', '')},
    'ping': {},
    'transfer_leader': {'transferee': ('open', 'a host command: the specification\'s transfer takes any target, nothing to bind')},
    'report_unreachable': {'id': ('open', 'a progress hint: moves no specification state')},
    'report_snapshot': {'id': ('open', 'a progress hint: moves no specification state'), 'status': ('open', 'a progress hint: moves no specification state')},
    'request_snapshot': {R: ('status', 'outside the gate (`outside_gate()` in its precondition)')},
    'on_entries_fetched': {'context': ('open', 'asynchronous log fetching: not scheduled (roadmap A10)')},
    'set_priority': {'priority': ('open', 'a local knob: moves no specification state')},
    'skip_bcast_commit': {'skip': ('open', 'a local knob: moves no specification state')},
    'set_batch_append': {'batch_append': ('open', 'a local knob: moves no specification state')},
    'apply_conf_change_v2': {'cc': ('contract', '`apply_pre(cc)`: the change applied is the log\'s entry\'s'), R: ('open', 'whether it is `Ok` is bound (`change_applies`); the `ConfState` returned is not')},
    'ready': {R: ('ready', '')},
    'has_ready': {R: ('status', '')},
    'on_persist_ready': {'number': ('record:reported', 'the host\'s report "persisted up to `number`"')},
    'advance': {'rd': ('contract', 'the Ready handed back: `ready_matches`; the report it implies goes through `on_persist_ready`'), R: ('ready', '')},
    'advance_checked': {'rd': ('contract', 'as `advance`, the records checked in exec'), R: ('ready', '')},
    'advance_append': {'rd': ('contract', 'as `advance`'), R: ('ready', '')},
    'advance_append_async': {'rd': ('contract', 'as `advance`')},
    'advance_apply': {},
    'advance_apply_to': {'applied': ('contract', 'at most what was delivered (`applied <= commit_since_index`) and `apply_ok`; no `Confirm(Applied)` event, no record')},
    'snap': {R: ('open', 'the pending snapshot, read-only, no contract here: the next `Ready` delivers it, and that delivery is on `delivered`')},
    'store': {R: ('contract', 'the host\'s own store, read-only')},
    'mut_store': {R: ('open', 'the host\'s own store, for its writes: outside the verified region; what it may write is the storage contract')},
    'term': {R: ('query', 'the replay\'s term')},
    'commit': {R: ('query', 'the replay\'s commit index')},
    'is_leader': {R: ('query', 'the replay\'s role')},
    'lemma_storage_of_record': {R: ('proof', '')},
    'lemma_restart_of_record': {R: ('proof', '')},
}
# accessors of what the host is handed
READY_TABLE = {
    'Ready': {
        'number': ('record:stored', 'the element\'s number (`handed_out`)'),
        'ss': ('open', 'the soft state (leader id, role): no contract binds it to the replay'),
        'hs': ('record:stored', 'the hard state to persist'),
        'read_states': ('contract', '`read_outs_ok_of`: every read output is a read the specification completed'),
        'take_read_states': ('contract', 'as `read_states`'),
        'entries': ('record:stored', 'the entries to persist'),
        'take_entries': ('record:stored', 'as `entries`'),
        'snapshot': ('record:stored', 'the snapshot to install; also delivered (`record:delivered`)'),
        'committed_entries': ('record:delivered', 'the entries for the application'),
        'take_committed_entries': ('record:delivered', 'as `committed_entries`'),
        'messages': ('record:sent', 'messages for the peers'),
        'take_messages': ('record:sent', 'as `messages`'),
        'persisted_messages': ('record:sent', 'messages to send after persisting'),
        'take_persisted_messages': ('record:sent', 'as `persisted_messages`'),
        'must_sync': ('open', 'an advisory flag: whether the write must be synchronous; no contract'),
    },
    'LightReady': {
        'commit_index': ('record:stored', 'the commit index to store'),
        'committed_entries': ('record:delivered', 'the entries for the application'),
        'take_committed_entries': ('record:delivered', 'as `committed_entries`'),
        'messages': ('record:sent', 'messages for the peers'),
        'take_messages': ('record:sent', 'as `messages`'),
    },
}
# what the node reads from the host's store
STORAGE_TABLE = {
    'initial_state': ('contract', 'the trait method\'s postcondition over the store\'s specification state'),
    'entries': ('contract', 'as above'),
    'term': ('contract', 'as above'),
    'first_index': ('contract', 'as above'),
    'last_index': ('contract', 'as above'),
    'snapshot': ('contract', 'as above'),
}

def split_top(s):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([{<': depth += 1
        elif ch in ')]}>': depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur); cur = ''
        else:
            cur += ch
    if cur.strip(): out.append(cur)
    return [x.strip() for x in out]

def positions(params, ret):
    ps = []
    for p in split_top(' '.join(params.split())):
        if p in ('&self', '&mut self', 'self'): continue
        name = p.split(':', 1)[0].strip()
        name = re.sub(r'^(Ghost|Tracked)\((\w+)\)$', r'\2', name)
        ps.append(re.sub(r'^mut\s+', '', name))
    if ret: ps.append(R)
    return ps

bad = []
fields = set(re.findall(r'^    pub (\w+): Tracked<crate::protocol::ghost_log_io::IoRec<', RAW, re.M))

def check_kind(where, kind):
    base = kind.split(':')[0]
    if base not in ('record', 'contract', 'query', 'config', 'status', 'ready', 'proof', 'open'):
        bad.append('%s: unknown kind `%s`' % (where, kind))
    if base == 'record' and kind.split(':')[1] not in fields:
        bad.append('%s: `RawNode` has no I/O record `%s`' % (where, kind.split(':')[1]))

# 1. Node's public functions
seen = set()
for m in re.finditer(r'^    pub (proof )?fn (\w+)\s*\(', NODE, re.M):
    proof, name = m.group(1), m.group(2)
    depth, k = 1, m.end()
    while depth:
        depth += {'(': 1, ')': -1}.get(NODE[k], 0); k += 1
    params = NODE[m.end():k - 1]
    rm = re.match(r'\s*->\s*([^\n{]*)', NODE[k:])
    ret = rm.group(1).strip() if rm else ''
    seen.add(name)
    if name not in NODE_TABLE:
        bad.append('node.rs: `%s` is not in the channel table' % name); continue
    want = positions(params, ret or proof)
    have = list(NODE_TABLE[name])
    if sorted(want) != sorted(have):
        bad.append('node.rs: `%s` has positions %s, the table has %s' % (name, want, have))
    for pos, (kind, _) in NODE_TABLE[name].items(): check_kind('%s.%s' % (name, pos), kind)
for name in NODE_TABLE:
    if name not in seen: bad.append('the channel table lists `%s`, which `Node` does not have' % name)

# 2. the accessors of Ready and LightReady
for ty, table in READY_TABLE.items():
    a = RAW.index('\nimpl %s {' % ty)
    b = RAW.index('\nimpl', a + 1)
    got = set(re.findall(r'^    pub fn (\w+)\s*\(', RAW[a:b], re.M))
    for g in sorted(got - set(table)): bad.append('raw_node.rs: `%s::%s` is not in the channel table' % (ty, g))
    for g in sorted(set(table) - got): bad.append('the channel table lists `%s::%s`, which does not exist' % (ty, g))
    for name, (kind, _) in table.items(): check_kind('%s::%s' % (ty, name), kind)

# 3. the Storage trait's executable methods
a = STORAGE.index('pub trait Storage')
depth, k = 0, STORAGE.index('{', a)
while True:
    depth += {'{': 1, '}': -1}.get(STORAGE[k], 0); k += 1
    if depth == 0: break
got = set(re.findall(r'^    fn (\w+)\s*\(', STORAGE[a:k], re.M))
for g in sorted(got - set(STORAGE_TABLE)): bad.append('storage.rs: `Storage::%s` is not in the channel table' % g)
for g in sorted(set(STORAGE_TABLE) - got): bad.append('the channel table lists `Storage::%s`, which the trait does not have' % g)

rows = []
for name, table in NODE_TABLE.items():
    for pos, (kind, note) in table.items(): rows.append(('Node::' + name, pos, kind, note))
for ty, table in READY_TABLE.items():
    for name, (kind, note) in table.items(): rows.append((ty + '::' + name, R, kind, note))
for name, (kind, note) in STORAGE_TABLE.items(): rows.append(('Storage::' + name, R, kind, note))

if '--table' in sys.argv:
    print('| function | position | kind | note |'); print('|---|---|---|---|')
    for f, pos, kind, note in rows: print('| `%s` | %s | %s | %s |' % (f, pos, kind, note))
    sys.exit(0)
if bad:
    print('raft-rs channels: %d violation(s)' % len(bad))
    for b in bad: print('  ' + b)
    sys.exit(1)
from collections import Counter
c = Counter(kind.split(':')[0] for _, _, kind, _ in rows)
print('raft-rs channels: %d positions (%s); %d open, each with its reason; no violation'
      % (len(rows), ', '.join('%s %d' % (k, c[k]) for k in ('record', 'contract', 'query', 'config', 'status', 'ready', 'proof', 'open')), c['open']))
