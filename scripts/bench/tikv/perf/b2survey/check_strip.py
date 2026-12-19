#!/usr/bin/env python3
"""List blanked regions (orig vs stripped) whose item is not a `mod`; flag large ones.
Usage: check_strip.py ORIG NT
"""
import os
import sys

ORIG, NT = sys.argv[1], sys.argv[2]
for root, dirs, files in os.walk(NT):
    for f in files:
        if not f.endswith('.rs'):
            continue
        p = os.path.join(root, f)
        rel = os.path.relpath(p, NT)
        a = open(os.path.join(ORIG, rel), encoding='utf-8', errors='replace').read().split('\n')
        b = open(p, encoding='utf-8').read().split('\n')
        i = 0
        while i < len(a):
            if a[i].strip() and not b[i].strip():
                j = i
                while j < len(a) and (not b[j].strip()):
                    j += 1
                region = [x.strip() for x in a[i:j] if x.strip()]
                head = next((x for x in region if not x.startswith('#[') and not x.startswith('//')), '')
                if not head.startswith(('mod ', 'pub mod', 'pub(crate) mod')) and (j - i) > 25:
                    print(f'{rel}:{i+1}-{j}\t{j-i}\t{head[:80]}')
                i = j
            else:
                i += 1
