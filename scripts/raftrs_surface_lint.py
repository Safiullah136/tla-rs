#!/usr/bin/env python3
"""[A26-2] The raft-rs port's public surface: a host outside the crate cannot reach into the node.

Checks, on the sources (docs/ghost-log/raftrs/roadmap.md A26-2):
1. `raw_node` is a `pub(crate)` module and `RawNode` is re-exported `pub(crate)` only (mod.rs, its prelude);
2. `Node`'s field is private, and `Node` implements no `Deref` / `DerefMut` / `AsRef` / `AsMut` / `Borrow`;
3. no public function of `Node` returns a reference, except the ones listed here with their reason;
4. no public function of `Node` takes a closure (a callback could be handed a reference into the node).
What it cannot see: a host that uses `unsafe` on a `Node`, and `Raft` used directly without a node (both outside
the theorem).
"""
import re, sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MOD = open(os.path.join(ROOT, 'src/ports/raftrs/mod.rs')).read()
NODE = open(os.path.join(ROOT, 'src/ports/raftrs/node.rs')).read()
# public functions of `Node` that return a reference, and why that is no way into the node
REF_OK = {
    'store': 'the store is the host\'s own component (read-only here)',
    'mut_store': 'the store is the host\'s own component; what it may write is the storage contract (A26-3)',
    'snap': 'the pending snapshot, read-only: the one the next `Ready` delivers (bound by `delivered`)',
}
bad = []
if not re.search(r'^pub\(crate\) mod raw_node;', MOD, re.M): bad.append('mod.rs: `raw_node` must be a pub(crate) module')
for m in re.finditer(r'^\s*pub use [^;]*\bRawNode\b[^;]*;', MOD, re.M): bad.append('mod.rs: `RawNode` is re-exported pub: ' + m.group(0).strip())
sm = re.search(r'pub struct Node<T: Storage> \{(.*?)\n\}', NODE, re.S)
if not sm: bad.append('node.rs: `Node` not found')
else:
    for f in re.finditer(r'^\s*(pub(\([^)]*\))?\s+)\w+\s*:', sm.group(1), re.M): bad.append('node.rs: `Node` has a non-private field: ' + f.group(0).strip())
for t in ('Deref', 'DerefMut', 'AsRef', 'AsMut', 'Borrow', 'BorrowMut'):
    if re.search(r'impl[^\n]*\b' + t + r'\b[^\n]*for\s+Node\b', NODE): bad.append('node.rs: `Node` implements ' + t)
nfn = 0
for m in re.finditer(r'^    pub fn (\w+)\s*\((.*?)\)\s*(->\s*([^\n{]*))?', NODE, re.M | re.S):
    nfn += 1
    name, params, ret = m.group(1), m.group(2), (m.group(4) or '')
    if '&' in ret and name not in REF_OK: bad.append('node.rs: `%s` returns a reference (%s)' % (name, ret.strip()))
    if re.search(r'\b(Fn|FnMut|FnOnce)\b', params): bad.append('node.rs: `%s` takes a closure' % name)
# [A26-3b] the `Persisted` mark has one writer, called at one place, right before the report joins its record
import glob
calls = []
for f in sorted(glob.glob(os.path.join(ROOT, 'src/ports/raftrs/**/*.rs'), recursive=True)):
    for i, line in enumerate(open(f).read().split('\n')):
        if re.search(r'\.ghost_mark_persisted\(', line): calls.append((os.path.relpath(f, ROOT), i + 1))
RAW = open(os.path.join(ROOT, 'src/ports/raftrs/raw_node.rs')).read()
if len(calls) != 1 or not calls[0][0].endswith('raw_node.rs'):
    bad.append('`ghost_mark_persisted` must be called at one place, in raw_node.rs: found %s' % calls)
elif not re.search(r'self\.raft\.ghost_mark_persisted\(number\);\n\s*self\.report_in\(number\);', RAW):
    bad.append('raw_node.rs: `ghost_mark_persisted(number)` must be followed by `report_in(number)`')
# [A26-4] a `ClientRequest` / `ProposeConfChange` has one writer (`Raft::append_entry`, which states that the action
# reads the entry it is handed), called at three places with these arguments: the automatic leave's empty
# configuration entry, a new leader's empty entry, and the proposal message's entries (the application's through
# `RawNode::propose`, or a follower's forwarded one).
RAFT = open(os.path.join(ROOT, 'src/ports/raftrs/raft.rs')).read()
def strip_comments(t): return re.sub(r'//[^\n]*', '', t)
RAFT_CODE = strip_comments(RAFT)
if len(re.findall(r'ActionLabel::ClientRequest\s*\{', RAFT_CODE)) != 1 or len(re.findall(r'ActionLabel::ProposeConfChange\s*\{', RAFT_CODE)) != 1:
    bad.append('raft.rs: `ClientRequest` / `ProposeConfChange` labels must be built at one place (`append_entry`)')
for f in sorted(glob.glob(os.path.join(ROOT, 'src/ports/raftrs/**/*.rs'), recursive=True)):
    if f.endswith('raft.rs') and '/raftrs/raft.rs' in f: continue
    if re.search(r'\.append_entry\(', strip_comments(open(f).read())): bad.append('%s: `append_entry` called outside raft.rs' % os.path.relpath(f, ROOT))
args = sorted(re.findall(r'self\.append_entry\((.*?)\)\s*\{', RAFT_CODE))
want = sorted(['&mut vec![entry]', '&mut vec![Entry::default()]', 'm.mut_entries()'])
if args != want: bad.append('raft.rs: `append_entry` call sites are %s, expected %s' % (args, want))
if not re.search(r'e\.data = data\.into\(\);\s*e\.context = context\.into\(\);\s*let ghost rq0[^\n]*\n\s*self\.request_in\(Ghost\([^\n]*Request::Propose \{ data: e\.data@ \}\)\);', strip_comments(RAW)):
    bad.append('raw_node.rs: `propose` must record the entry\'s payload (`request_in`) right after building it')
if bad:
    print('raft-rs public surface: %d violation(s)' % len(bad))
    for b in bad: print('  ' + b)
    sys.exit(1)
print('raft-rs public surface: `RawNode` crate-private, `Node` opaque, %d public functions, %d listed references (%s); no violation'
      % (nfn, len(REF_OK), ', '.join(sorted(REF_OK))))
