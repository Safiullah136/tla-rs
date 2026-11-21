#!/usr/bin/env python3
"""What each step asks of its caller, case by case (theory/contract-framework.md §8.2).

A step is an entry point that requires the case's invariant (the steps of step_contracts.py). Its other premises are
what the proof asks of the host: the gate (which inputs and states the certificate covers) and the host contract
(what the host must have done before the call). This script lists them, read from the source, so that the list is
the code's and not a hand-written one. It checks nothing.

Usage (from the repository root):
  python3 scripts/locality/step_premises.py funcs.json            # every case
  python3 scripts/locality/step_premises.py funcs.json raft-rs    # one case
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import step_contracts as sc  # noqa: E402
from audit_surface import CASES, load, rel  # noqa: E402


def premises(f, name, files):
    """The clauses of the function's `requires`, as source text (comments dropped, split at top-level commas)."""
    def grab(lines, lo, hi):
        start = next((i for i in range(lo, hi) if re.search(r'\bfn ' + re.escape(name) + r'\b', lines[i])), None)
        if start is None:
            return None
        text = []
        for i in range(start, len(lines)):
            if re.match(r'^\s*\{\s*$', lines[i]):
                break
            text.append(re.sub(r'//.*', '', lines[i]))
        return '\n'.join(text)
    text = None
    try:
        lines = open(f['file']).read().split('\n')
        lo = max(0, f.get('line_lo', 1) - 1)
        text = grab(lines, lo, min(len(lines), lo + 60))
    except OSError:
        pass
    for path in ([] if text else files):
        try:
            ls = open(path).read().split('\n')
        except OSError:
            continue
        text = grab(ls, 0, len(ls))
        if text:
            break
    if not text:
        return None
    m = re.search(r'\brequires\b', text)
    if not m:
        return []
    body = text[m.end():]
    e = re.search(r'\b(ensures|decreases|opens_invariants|no_unwind)\b', body)
    if e:
        body = body[:e.start()]
    out, cur, d = [], '', 0
    for ch in body:
        if ch in '([{':
            d += 1
        elif ch in ')]}':
            d -= 1
        if ch == ',' and d == 0:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    out.append(cur)
    return [' '.join(c.split()) for c in out if c.strip()]


def main():
    by = load(sys.argv[1])
    names = sys.argv[2:] or list(sc.STEPS)
    total = 0
    for name in names:
        case, step = CASES.get(name, {}), sc.STEPS[name]
        files = [path for _, path, _ in (step.get('entries') or case.get('entries', [])) if path]
        rows = sc.audit(name, by)
        print(f'## {name}: {len(rows)} steps\n')
        print('| step | premises other than the invariant | where |')
        print('|---|---|---|')
        n = 0
        for r in rows:
            f = by[r['path']]
            invs = {sc.last(q) for q in sc.refs(f, 'require') if re.search(step['inv'], q)} | set(r['inv'])
            ps = premises(f, r['name'], files)
            if ps is None:
                cell = '(source not found)'
            else:
                keep = [p for p in ps if not any(re.fullmatch(r'(old\(self\)|self)\.' + re.escape(i) + r'\(\)', p) for i in invs)]
                n += len(keep)
                cell = '<br>'.join('`' + p.replace('|', '\\|') + '`' for p in keep) or '-'
            print(f"| `{r['name']}` | {cell} | `{r['file']}:{r['line']}` |")
        print(f'\n{n} premises.\n')
        total += n
    print(f'Total: {total} premises over {len(names)} cases.')


if __name__ == '__main__':
    main()
