#!/usr/bin/env python3
"""Find member-access chains rooted at a RawNode handle in a stripped tree.
Usage: chains.py DIR ROOT_REGEX [ROOT_REGEX...]
Prints TSV: file  line  chain  write?  context
A chain is the root followed by up to 4 `.name` / `.name(` components (whitespace and
newlines allowed between). write? = '=' if the chain is directly followed by an assignment
operator, 'mut' if a component is a known mutating method call.
"""
import os
import re
import sys

DIR = sys.argv[1]
roots = sys.argv[2:]
ROOT = re.compile(r'(?<![\w])(?:' + '|'.join(roots) + r')')
COMP = re.compile(r'\s*\.\s*(\w+)(\s*(?:::<[^>]*>)?\s*\()?')
ASSIGN = re.compile(r'\s*(=(?!=)|\+=|-=|\|=|&=)')

for root, dirs, files in os.walk(DIR):
    for f in files:
        if not f.endswith('.rs'):
            continue
        p = os.path.join(root, f)
        rel = os.path.relpath(p, DIR)
        text = open(p, encoding='utf-8').read()
        lines = text.split('\n')
        for m in ROOT.finditer(text):
            # skip comments
            ls = text.rfind('\n', 0, m.start()) + 1
            if '//' in text[ls:m.start()]:
                continue
            pos = m.end()
            comps = []
            while len(comps) < 5:
                c = COMP.match(text, pos)
                if not c:
                    break
                name = c.group(1)
                comps.append(name + ('()' if c.group(2) else ''))
                pos = c.end()
                if c.group(2):
                    # skip the argument list
                    depth = 1
                    while pos < len(text) and depth:
                        if text[pos] == '(':
                            depth += 1
                        elif text[pos] == ')':
                            depth -= 1
                        pos += 1
            if not comps:
                continue
            write = ''
            if ASSIGN.match(text, pos) and not comps[-1].endswith('()'):
                write = '='
            line = text.count('\n', 0, m.start()) + 1
            ctx = lines[line - 1].strip()[:140]
            print(f"{rel}\t{line}\t{'.'.join(comps)}\t{write}\t{ctx}")
