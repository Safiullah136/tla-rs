#!/usr/bin/env python3
"""[A26-2] Generates src/ports/raftrs/node.rs: `Node<T>`, the raft-rs port's public node type.

`Node` wraps `RawNode` in a private field and forwards the node's API, each function with `RawNode`'s contract
restated over the wrapper's view (`self@`, the wrapped node as specifications see it). `RawNode` itself and its
module are `pub(crate)`: a host outside the crate can hold a `Node` only, so it reaches the node's state through
these functions and nothing else. The contracts are copied by this script, not by hand:

    python3 scripts/raftrs_node_gen.py            # rewrite src/ports/raftrs/node.rs
    python3 scripts/raftrs_node_gen.py --check    # fail if the file differs (the gate's lint job)
"""
import re, sys, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'src/ports/raftrs/raw_node.rs')
OUT = os.path.join(ROOT, 'src/ports/raftrs/node.rs')

# Public functions of `RawNode` the wrapper does not forward, with the reason.
SKIP = {
    'new': 'the ungated constructor: it promises the node\'s shape only, not `wf()`; a host starts from `new_gated` or `new_from_store`',
    'with_default_logger': 'behind raft-rs\'s `default-logger` feature, which this crate does not have',
    'status': 'borrows the node (`Status` holds a reference to the progress tracker): internal state past IOMatch',
    'store': 'written by hand below (the store is the host\'s component)',
    'mut_store': 'written by hand below (outside the verified region, as in `RawNode`)',
}
CONSTRUCTORS = {'new_gated', 'new_from_store'}

TEMPLATE_POST = [
    'self@.wf()',
    'crate::protocol::Raft::ghost_log::log_grows(old(self)@.raft.log@@, self@.raft.log@@)',
    'crate::protocol::ghost_log_exec::grows(old(self)@.sent@@, self@.sent@@)',
    'crate::protocol::ghost_log_exec::grows(old(self)@.recvd@@, self@.recvd@@)',
    'crate::protocol::ghost_log_exec::grows(old(self)@.delivered@@, self@.delivered@@)',
    'self@.deliver_base@ == old(self)@.deliver_base@',
    'crate::protocol::ghost_log_exec::grows(old(self)@.stored@@, self@.stored@@)',
    'crate::protocol::ghost_log_exec::grows(old(self)@.reported@@, self@.reported@@)',
    'crate::protocol::ghost_log_exec::grows(old(self)@.requested@@, self@.requested@@)',
    'self@.recv_base@ == old(self)@.recv_base@',
    'self@.raft.c == old(self)@.raft.c',
    'self@.raft.universe() == old(self)@.raft.universe()',
]

def split_top(s, sep=','):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '([{<': depth += 1
        elif ch in ')]}>': depth -= 1
        if ch == sep and depth == 0:
            out.append(cur); cur = ''
        else:
            cur += ch
    if cur.strip(): out.append(cur)
    return [x.strip() for x in out]

def lift(text, constructor):
    """A clause of `RawNode`'s contract, restated over the wrapper."""
    t = text
    t = t.replace('old(self)', 'old(self)@')
    t = re.sub(r'\bself\.', 'self@.', t)
    t = t.replace('Self::', 'RawNode::<T>::')
    if constructor:
        t = t.replace('r.unwrap()', 'r.unwrap()@')
    return t

def parse(lines):
    fns, in_verus, in_impl, step_next = [], False, False, False
    i = 0
    while i < len(lines):
        l = lines[i]
        if l.startswith('verus! {'): in_verus = True
        elif l.startswith('} // verus!'): in_verus = False
        elif l.startswith('impl<T: Storage> RawNode<T> {'): in_impl = True
        elif l.startswith('}') and not l.startswith('} //'): in_impl = False
        if l.strip() == 'step_contract! {': step_next = True
        m = re.match(r'    pub fn (\w+)', l)
        if m and in_impl:
            name = m.group(1)
            if not in_verus:   # no contract to read; do not scan past the region marks
                fns.append(dict(name=name, sig=[l], verified=False, step=False, line=i + 1))
                step_next = False
                i += 1
                continue
            # the signature runs to the body's opening brace: a line that is `    {`, or the header's own `{`
            j, sig = i, []
            while True:
                sig.append(lines[j])
                if lines[j].rstrip() == '    {' or (j == i and lines[j].rstrip().endswith('{') and 'requires' not in lines[j]):
                    break
                if lines[j].rstrip().endswith('{') and j > i and not re.match(r'\s+(requires|ensures)', lines[j]) and lines[j].startswith('    {'):
                    break
                j += 1
            fns.append(dict(name=name, sig=sig, verified=in_verus, step=step_next, line=i + 1))
            step_next = False
            i = j
        i += 1
    return fns

def build(fn):
    name = fn['name']
    text = '\n'.join(fn['sig'])
    text = re.sub(r'\{\s*$', '', text.rstrip()).rstrip()
    text = re.sub(r'//[^\n]*', '', text)            # comments stay in raw_node.rs
    text = '\n'.join(x.rstrip() for x in text.split('\n') if x.strip())
    head_end = len(text)
    for kw in ('requires', 'ensures'):
        m = re.search(r'\n\s+' + kw + r'\b', text)
        if m: head_end = min(head_end, m.start())
    head, tail = text[:head_end], text[head_end:]
    hm = re.match(r'\s*pub fn (\w+)\s*\(', head)
    depth, k = 1, hm.end()
    while depth:
        depth += {'(': 1, ')': -1}.get(head[k], 0); k += 1
    params, ret = head[hm.end():k - 1], head[k:].strip()
    plist = split_top(' '.join(params.split()))
    recv = plist[0] if plist and plist[0] in ('&self', '&mut self', 'self') else None
    args = []
    for p in (plist[1:] if recv else plist):
        pat = p.split(':', 1)[0].strip()
        args.append(re.sub(r'^mut\s+', '', pat))
    constructor = name in CONSTRUCTORS
    pre = post = ''
    mr = re.search(r'\n\s+requires\b(.*?)(?=\n\s+ensures\b|\Z)', tail, re.S)
    me = re.search(r'\n\s+ensures\b(.*)\Z', tail, re.S)
    if mr: pre = mr.group(1).strip().rstrip(',')
    if me: post = me.group(1).strip().rstrip(',')
    pres = (['old(self)@.wf()'] if fn['step'] else []) + ([lift(pre, constructor)] if pre else [])
    posts = (TEMPLATE_POST if fn['step'] else []) + ([lift(post, constructor)] if post else [])
    ret = ret.replace('Result<Self>', 'Result<Node<T>>')
    out = ['    /// `RawNode::%s`.' % name,
           '    pub fn %s(%s)%s' % (name, ', '.join(plist), (' ' + ret) if ret else '')]
    if pres: out += ['        requires'] + ['            %s,' % c for c in pres]
    if posts: out += ['        ensures'] + ['            %s,' % c for c in posts]
    call = ', '.join(args)
    out.append('    {')
    if constructor:
        out += ['        match RawNode::%s(%s) {' % (name, call),
                '            Ok(inner) => Ok(Node { inner }),',
                '            Err(e) => Err(e),',
                '        }']
    elif recv:
        out.append('        self.inner.%s(%s)' % (name, call))
    else:
        out.append('        RawNode::<T>::%s(%s)' % (name, call))
    out.append('    }')
    return '\n'.join(out)

def main():
    lines = open(SRC).read().split('\n')
    uses = [l for l in lines[:lines.index('verus! {')] if l.startswith('use ')]
    fns = parse(lines)
    fwd, skipped = [], []
    for fn in fns:
        if fn['name'] in SKIP: skipped.append((fn['name'], SKIP[fn['name']])); continue
        if not fn['verified']: skipped.append((fn['name'], 'outside the verified region in `RawNode` (no contract to carry)')); continue
        fwd.append(build(fn))
    doc = ['//! [A26-2] `Node`: the raft-rs port\'s node as a host outside the crate holds it. GENERATED by',
           '//! `scripts/raftrs_node_gen.py` from `raw_node.rs`: do not edit; change the script or `RawNode` and regenerate.',
           '//!',
           '//! `Node` wraps a `RawNode` in a private field. `RawNode` and its module are `pub(crate)`, so outside the crate',
           '//! the node\'s state (`raft`, the delivery cursor, the I/O records) cannot be named: a host calls the functions',
           '//! below and nothing else. Each forwards to `RawNode`\'s function of the same name and carries its contract,',
           '//! restated over `self@`, the wrapped node as specifications see it (the step template for the steps). The',
           '//! queries at the end return projections of the replayed specification state.',
           '//!',
           '//! Not forwarded:']
    doc += ['//! - `%s`: %s' % s for s in skipped]
    body = '\n\n'.join(fwd)
    text = '\n'.join(doc) + '\n\n' + '\n'.join(uses) + '''
use crate::ports::raftrs::raw_node::*;
type Bytes = crate::ports::raftrs::eraftpb::Bytes;

verus! {

/// [A26-2] The node a host holds: a `RawNode` it cannot look into.
pub struct Node<T: Storage> {
    inner: RawNode<T>,
}

impl<T: Storage> Node<T> {
    /// The wrapped node, for specifications (no executable access).
    pub closed spec fn view(&self) -> RawNode<T> {
        self.inner
    }

''' + body + '''

    /// The store, read-only. The store is the host's component: what it holds is the storage contract's business.
    pub fn store(&self) -> &T {
        self.inner.store()
    }

    /// [A26-3b] `RawNode::lemma_storage_of_record`: the storage contract from the record. The host shows that its
    /// store holds what the last element of `stored` handed out (`store_holds`: the store and what crossed); with
    /// `window_as_handed`, which `ready` ensures, the window and snapshot clauses of `persist_storage_ok` follow.
    pub proof fn lemma_storage_of_record(&self)
        requires
            self@.wf(),
            self@.window_as_handed(),
            crate::ports::raftrs::surface::bindings::store_holds(self@.raft.r.raft_log.store, self@.stored@@.last()),
        ensures
            self@.persist_records_ok() && self@.raft.r.store_hs_core_ok() ==> self@.persist_storage_ok(),
    {
        self.inner.lemma_storage_of_record();
    }

    /// [A26-3b] `RawNode::lemma_restart_of_record`: the restart's store clauses from the record. A host that has
    /// persisted the last element of `stored` holds the last certificate's log, and its hard state when the
    /// element carries one: what `lemma_restart_cert_of_store` asks of the store about a certificate.
    pub proof fn lemma_restart_of_record(&self)
        requires
            self@.wf(),
            self@.window_as_handed(), self@.cert_as_handed(),
            crate::ports::raftrs::surface::bindings::store_holds(self@.raft.r.raft_log.store, self@.stored@@.last()),
            self@.stored@@.last().snapshot is None,
            self@.stored@@.last().entries.len() > 0 ==>
                self@.raft.r.raft_log.store.spec_last_index() == self@.stored@@.last().entries.last().index,
        ensures
            RawNode::<T>::store_log_agrees(self@.raft.universe(), self@.raft.r.raft_log.store, self@.raft.last_cert().view.log),
            self@.stored@@.last().hs is Some && self@.raft.r.raft_log.store.spec_hard_state() == self@.stored@@.last().hs.unwrap()
                ==> self@.raft.r.raft_log.store.spec_hard_state() == self@.raft.last_cert().durable,
    {
        self.inner.lemma_restart_of_record();
    }

    // ---------------------------------------------------------------
    // Queries: projections of the replayed specification state
    // ---------------------------------------------------------------

    /// The node's term: the replay's.
    pub fn term(&self) -> (r: u64)
        requires self@.wf(),
        ensures r as int == replay(self@.raft.log@@).current_term,
    {
        self.inner.raft.r.term
    }

    /// The node's commit index: the replay's.
    pub fn commit(&self) -> (r: u64)
        requires self@.wf(),
        ensures r as int == replay(self@.raft.log@@).commit_index,
    {
        self.inner.raft.r.raft_log.committed
    }

    /// Whether the node leads: the replay's role.
    pub fn is_leader(&self) -> (r: bool)
        requires self@.wf(),
        ensures r == (replay(self@.raft.log@@).role is Leader),
    {
        self.inner.raft.r.state == StateRole::Leader
    }
}

} // verus!

impl<T: Storage> Node<T> {
    /// The store, for the host's writes (outside the verified region, as `RawNode::mut_store`): what the host may
    /// write is the storage contract (`docs/ghost-log/raftrs/coupling.md` 7.4).
    #[inline]
    pub fn mut_store(&mut self) -> &mut T {
        self.inner.mut_store()
    }
}
'''
    if '--check' in sys.argv:
        cur = open(OUT).read() if os.path.exists(OUT) else ''
        if cur != text:
            print('src/ports/raftrs/node.rs is not what scripts/raftrs_node_gen.py generates: regenerate it'); sys.exit(1)
        print('raft-rs Node: %d functions forwarded, %d not forwarded, file up to date' % (len(fwd), len(skipped)))
    else:
        open(OUT, 'w').write(text)
        print('wrote %s: %d functions forwarded, %d not forwarded' % (os.path.relpath(OUT, ROOT), len(fwd), len(skipped)))

main()
