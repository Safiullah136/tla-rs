#!/usr/bin/env python3
"""Count use sites of every raft/raft_proto item per crate, in a stripped tree.

Method: for each file, the items it imports from raft/raft_proto (use statements) are
resolved to leaf names; every occurrence of the leaf identifier outside use statements and
outside // comments counts as one site. Module imports (`raft::eraftpb`, `raft` itself,
`raft_proto`) count `eraftpb::Name` / `raft::Name` qualified paths instead. `prelude::*`
imports count occurrences of every prelude name. Inline fully-qualified `raft::a::b` paths
count as a site of `raft::a::b`'s first item below raft (e.g. raft::Error::Store -> raft::Error
plus variant noted).
Usage: item_sites.py NT_DIR REFS_TSV > out.tsv
Output TSV: crate item sites files example1 example2 example3
"""
import collections
import os
import re
import sys

NT, REFS = sys.argv[1], sys.argv[2]
PRELUDE = ['ConfChange', 'ConfChangeSingle', 'ConfChangeTransition', 'ConfChangeType',
           'ConfChangeV2', 'ConfState', 'Entry', 'EntryType', 'HardState', 'Message',
           'MessageType', 'Snapshot', 'SnapshotMetadata', 'Config', 'Raft', 'RaftState',
           'Storage', 'Peer', 'RawNode', 'Ready', 'SnapshotStatus', 'Progress', 'Status',
           'ReadOnlyOption', 'ReadState']
EPB = set(PRELUDE[:13])

imports = collections.defaultdict(set)  # file -> set of full item paths
paths = []
crate_of = {}
for line in open(REFS):
    c, f, ln, kind, item = line.rstrip('\n').split('\t')
    crate_of[f] = c
    if kind == 'use':
        imports[f].add(item)
    else:
        paths.append((c, f, int(ln), item))


def norm(item):
    # raft::prelude::X and raft_proto::eraftpb::X -> raft::eraftpb::X for proto types
    m = re.match(r'(raft|raft_proto)::(prelude|eraftpb)::(\w+)(.*)$', item)
    if m and m.group(3) in EPB:
        return 'eraftpb::' + m.group(3) + m.group(4)
    if m:
        return 'raft::' + m.group(3) + m.group(4)
    return item


sites = collections.defaultdict(list)  # (crate, item) -> [(file, line)]


def strip_uses_and_comments(text):
    out = list(text)
    for um in re.finditer(r'(?<![\w])use\s', text):
        e = text.find(';', um.end())
        for k in range(um.start(), e + 1):
            if out[k] != '\n':
                out[k] = ' '
    t = ''.join(out)
    t = re.sub(r'//[^\n]*', lambda m: ' ' * len(m.group(0)), t)
    return t


for f, items in imports.items():
    text = strip_uses_and_comments(open(os.path.join(NT, f), encoding='utf-8').read())
    c = crate_of[f]

    def add(item, pos):
        sites[(c, norm(item))].append((f, text.count('\n', 0, pos) + 1))

    for item in items:
        alias = ''
        if '|' in item:
            item, alias = item.split('|')
        leaf = alias or item.split('::')[-1]
        if item in ('raft', 'raft_proto'):
            continue  # qualified raft:: paths are counted from the path list
        if item.endswith('::eraftpb'):
            for m in re.finditer(r'(?<![\w:])eraftpb::(\w+)(::\w+)?', text):
                add('raft::eraftpb::' + m.group(1), m.start())
            continue
        if leaf == '*':
            for name in PRELUDE:
                if name not in EPB:
                    continue  # non-proto prelude names are shadowed too often; checked by hand
                for m in re.finditer(r'(?<![\w:])' + name + r'\b(?!\s*::\s*new\b(?!\())', text):
                    add('raft::prelude::' + name, m.start())
            continue
        if item.endswith('::self'):
            continue
        for m in re.finditer(r'(?<![\w.:])' + re.escape(leaf) + r'\b', text):
            add(item, m.start())

for c, f, ln, item in paths:
    parts = item.split('::')
    # raft::Error::Store -> keep two levels for enums, else first level below raft
    if item in ('raft::raft', 'raft::ALL_ERROR_CODES'):
        continue  # comment in tikv_util / error_code's own `raft` module (bin.rs)
    head = '::'.join(parts[:2]) if parts[1] not in ('eraftpb', 'prelude') else '::'.join(parts[:3])
    sites[(c, norm(head))].append((f, ln))

for (c, item), lst in sorted(sites.items(), key=lambda kv: (kv[0][0], -len(kv[1]))):
    files = sorted(set(f for f, _ in lst))
    ex = [f"{f}:{l}" for f, l in lst[:3]]
    print('\t'.join([c, item, str(len(lst)), str(len(files))] + ex))
