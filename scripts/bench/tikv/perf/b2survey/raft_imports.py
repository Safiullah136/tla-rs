#!/usr/bin/env python3
"""List every item imported from `raft` / `raft_proto` per file (in a stripped tree), and
every inline `raft::a::b` path use outside `use` statements.
Usage: raft_imports.py NT_DIR
Prints TSV: crate  file  line  kind(use|path)  item
"""
import os
import re
import sys

NT = sys.argv[1]


def crate_of(rel):
    p = rel.split('/')
    if p[0] == 'components':
        return p[1]
    if p[0] == 'cmd':
        return p[1]
    return 'tikv(src)'


def expand(prefix, body):
    """Expand a use-tree body like 'a::{b, c::{d, e as f}}, g' with prefix."""
    items = []
    depth = 0
    cur = ''
    parts = []
    for ch in body:
        if ch == '{':
            depth += 1
        elif ch == '}':
            depth -= 1
        if ch == ',' and depth == 0:
            parts.append(cur)
            cur = ''
        else:
            cur += ch
    parts.append(cur)
    for part in parts:
        part = part.strip()
        if not part:
            continue
        m = re.match(r'^([^{]*?)\{(.*)\}$', part, re.S)
        if m:
            sub = m.group(1).strip().rstrip(':').rstrip(':')
            newp = prefix + ('::' + sub if sub else '')
            items += expand(newp, m.group(2))
        else:
            am = re.match(r'^(.*?)\s+as\s+(\w+)$', part)
            alias = ''
            if am:
                part, alias = am.group(1).strip(), am.group(2)
            if part == 'self':
                items.append(prefix + ('|' + alias if alias else ''))
            else:
                items.append(prefix + '::' + part + ('|' + alias if alias else ''))
    return items


USE_RE = re.compile(r'\buse\s+(::)?(raft|raft_proto)\s*::\s*', re.S)
for root, dirs, files in os.walk(NT):
    for f in files:
        if not f.endswith('.rs'):
            continue
        p = os.path.join(root, f)
        rel = os.path.relpath(p, NT)
        text = open(p, encoding='utf-8').read()
        # grouped use statements: `use {a, raft::{...}}` is rare; also handle use statements
        # whose tree contains raft:: at top of a group: `use {raft::x, ...}` ignored.
        for m in USE_RE.finditer(text):
            start = m.start()
            end = text.find(';', m.end())
            body = text[m.end():end]
            line = text.count('\n', 0, start) + 1
            body = re.sub(r'\s+', ' ', body).strip()
            if body.startswith('{') and body.endswith('}'):
                its = expand(m.group(2), body[1:-1])
            else:
                its = expand(m.group(2), body)
            for it in its:
                print(f"{crate_of(rel)}\t{rel}\t{line}\tuse\t{it}")
        # inline path uses (not inside any use statement)
        spans = []
        for um in re.finditer(r'(?<![\w])use\s', text):
            e = text.find(';', um.end())
            spans.append((um.start(), e))
        import bisect
        starts = [a for a, _ in spans]
        for mm in re.finditer(r'(?<![\w:])(raft|raft_proto)::((?:\w+::)*\w+)', text):
            k = bisect.bisect_right(starts, mm.start()) - 1
            if k >= 0 and spans[k][0] <= mm.start() <= spans[k][1]:
                continue
            lineno = text.count('\n', 0, mm.start()) + 1
            print(f"{crate_of(rel)}\t{rel}\t{lineno}\tpath\t{mm.group(1)}::{mm.group(2)}")
