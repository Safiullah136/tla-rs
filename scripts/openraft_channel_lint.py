#!/usr/bin/env python3
"""[OCH-7, OCH-8] The channels of the OpenRaft port: a host reaches the node through `Node`'s functions and nothing
else, and every such function has a kind.

`Node` (src/ports/openraft/core/node.rs) wraps the carrier in a private field; its module is the only one that can
name the field, so the compiler keeps a host out of the node's state, even a host compiled into the crate (the
differential harness is). This lint checks what the compiler does not:

1. `Node` has one field, private, and no `Deref`/`AsRef`/`Borrow` gives the carrier out; no function of `Node` hands
   out a `&mut` into the node.
2. Every function of `Node` carries one kind in its comment:
     step    forwards to a verified function of the port whose contract keeps the invariant
     query   verified in `Node`: a value of the node's state, stated against the replay under the invariant
     report  verified in `Node`: the host tells the node something it did; the invariant is kept
     release verified in `Node`: replies leave the node; what left is what the log holds, no earlier than allowed
     read    hands the host a value or a shared reference of the node's state; no projection of the replay is stated
     write   a trusted pass-through: the host changes the node's state or takes something off one of its queues
     config  a configuration constant or the constructor
   `read` and `write` are the open positions. Their names are listed below: adding one means changing this file.
3. The reference host (scripts/bench/openraft/diff/port_prelude.rs and the shared driver diff_common.rs) names neither
   the carrier nor the Engine: it would otherwise build a node of its own beside `Node`.

    scripts/openraft_channel_lint.py            # check
    scripts/openraft_channel_lint.py --table    # print the functions by kind, as Markdown
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NODE = 'src/ports/openraft/core/node.rs'
HOSTS = ['scripts/bench/openraft/diff/port_prelude.rs', 'scripts/bench/openraft/diff/diff_common.rs']

# the open positions, by name: a new one is a change of this list
READS = {'leader_ref', 'membership_ref', 'server_state', 'io_state', 'earliest_read_deadline'}
WRITES = {'take_responders_upto', 'take_responders_from'}
# what a host file may not name
FORBIDDEN = [r'\.engine\b', r'\bCoreProtocol\b', r'\.inner\b', r'\bclient_responders\b', r'\bpending_reads\b',
             r'\bEngine::new\b', r'\bEng::new\b', r'core::protocol\b']

KINDS = ('step', 'query', 'report', 'release', 'read', 'write', 'config')
bad = []
src = open(os.path.join(ROOT, NODE)).read()

# 1. the wrapper's shape
m = re.search(r'pub\(crate\) struct Node \{(.*?)\n\}', src, re.S)
if not m:
    bad.append('%s: `Node` not found' % NODE)
else:
    fields = [l.strip() for l in m.group(1).split('\n') if l.strip() and not l.strip().startswith('//')]
    if len(fields) != 1 or re.match(r'pub', fields[0]):
        bad.append('%s: `Node` must have one field, private: found %s' % (NODE, fields))
for t in ('Deref', 'DerefMut', 'AsRef', 'AsMut', 'Borrow', 'BorrowMut'):
    if re.search(r'impl[^\n]*\b' + t + r'\b[^\n]*for\s+Node\b', src): bad.append('%s: `Node` implements %s' % (NODE, t))

# 2. every function has a kind
rows = []
for m in re.finditer(r'((?:    ///[^\n]*\n)+)    pub\(crate\) fn (\w+)\s*\(', src):
    doc, name = m.group(1), m.group(2)
    depth, k = 1, m.end()
    while depth:
        depth += {'(': 1, ')': -1}.get(src[k], 0); k += 1
    ret = re.match(r'\s*->\s*([^\n{]*)', src[k:])
    ret = ret.group(1).strip() if ret else ''
    km = re.match(r'\s*/// \[(\w+)\] ?(.*)', doc)
    if not km or km.group(1) not in KINDS:
        bad.append('%s: `%s` has no kind (one of %s) at the start of its comment' % (NODE, name, ', '.join('[%s]' % k for k in KINDS))); continue
    note = ' '.join(l.strip()[3:].strip() for l in doc.strip().split('\n'))
    note = re.sub(r'^\[\w+\]\s*', '', note)
    rows.append((name, km.group(1), note))
    if '&mut' in ret: bad.append('%s: `%s` returns a mutable reference into the node (%s)' % (NODE, name, ret))
n_fns = len(re.findall(r'^    pub\(crate\) fn \w+', src, re.M))
if n_fns != len(rows) + sum(1 for b in bad if 'has no kind' in b):
    bad.append('%s: %d functions, %d with a comment the lint could read' % (NODE, n_fns, len(rows)))
if re.search(r'^    pub fn |^    fn ', src, re.M): bad.append('%s: a function of `Node` that is not `pub(crate)`' % NODE)
reads = {n for n, k, _ in rows if k == 'read'}
writes = {n for n, k, _ in rows if k == 'write'}
if reads != READS: bad.append('%s: the `read` functions are %s; this lint lists %s' % (NODE, sorted(reads), sorted(READS)))
if writes != WRITES: bad.append('%s: the `write` functions are %s; this lint lists %s' % (NODE, sorted(writes), sorted(WRITES)))

# 3. the reference host does not go round the wrapper
for h in HOSTS:
    text = re.sub(r'//[^\n]*', '', open(os.path.join(ROOT, h)).read())
    for pat in FORBIDDEN:
        for mm in re.finditer(pat, text):
            line = text.count('\n', 0, mm.start()) + 1
            bad.append('%s:%d: names `%s`: a host reaches the node through `Node` only' % (h, line, mm.group(0)))
if not re.search(r'pub\(crate\) type Core = crate::ports::openraft::core::node::Node;', open(os.path.join(ROOT, HOSTS[0])).read()):
    bad.append('%s: the host\'s node type must be `Node`' % HOSTS[0])

if '--table' in sys.argv:
    print('| function | kind | note |'); print('|---|---|---|')
    for name, kind, note in rows: print('| `Node::%s` | %s | %s |' % (name, kind, note))
    sys.exit(0)
if bad:
    print('OpenRaft channels: %d violation(s)' % len(bad))
    for b in bad: print('  ' + b)
    sys.exit(1)
from collections import Counter
c = Counter(k for _, k, _ in rows)
print('OpenRaft channels: `Node` closed (one private field), %d functions (step %d, query %d, report %d, release %d, read %d, write %d, config %d); %d open (read + write), listed by name; the reference host names neither the carrier nor the Engine; no violation'
      % (len(rows), c['step'], c['query'], c['report'], c['release'], c['read'], c['write'], c['config'], c['read'] + c['write']))
