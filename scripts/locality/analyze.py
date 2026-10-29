#!/usr/bin/env python3
"""Locality metrics over parse_vir.py output.

Goal = a verified exec function (not external_body, has a body) in a chosen set
of modules. For each goal:

  M1  spec dependency: definitions named in its requires/ensures (direct), and
      the closure through spec-function bodies (what one must read to understand
      the goal statement). Variant 'opaque-stop' does not unfold opaque spec fns.
  M2  proof context: M1 plus everything its body references; callees and lemmas
      contribute only their contracts (requires/ensures), spec fns their bodies.
      Reported as definitions and as modules (~files).
  M3  fan-in: for each definition, how many goals have it in their M1 closure
      (a change to it changes those goal statements) or M2 closure.

Only crate definitions count (vstd/core/alloc/std excluded).
"""
import json
import statistics
import sys
from collections import Counter, defaultdict

EXTERNAL = ('vstd::', 'core::', 'alloc::', 'std::', 'builtin::')


def load(path):
    fs = json.load(open(path))
    by = {}
    for f in fs:
        p = f['path']
        if p and p not in by:
            by[p] = f
    return by


def crate(p):
    return not p.startswith(EXTERNAL)


def contract(f):
    s = f['sections']
    return set(s.get('require', [])) | set(s.get('ensure', [])) | set(s.get('returns', []))


def spec_refs(f):
    s = f['sections']
    out = set()
    for k in ('require', 'ensure', 'body', 'decrease', 'returns'):
        out |= set(s.get(k, []))
    return out


def closure(by, start, mode_contract_only, stop_opaque=False, stop_pred=None, expand=None):
    """start: set of paths. Spec fns are unfolded (body+contract); exec/proof
    fns contribute their contract only. `stop_opaque` stops at every opaque spec fn;
    `stop_pred(f)` (if given) decides per function where unfolding stops (A17: only
    the common library's opaque predicates, not the port's own). `expand(p, f)` adds paths a reached
    function stands for (A17b: a trait method declaration stands for the instance's implementation)."""
    seen = set()
    stack = [p for p in start if crate(p)]
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        f = by.get(p)
        if f is None:
            continue
        if f['mode'] == 'Spec':
            stop = stop_pred(f) if stop_pred is not None else (stop_opaque and f.get('opaque'))
            if stop:
                nxt = contract(f)
            else:
                nxt = spec_refs(f)
        else:
            nxt = contract(f) if mode_contract_only else spec_refs(f)
        if expand is not None:
            nxt = set(nxt) | set(expand(p, f))
        for q in nxt:
            if crate(q) and q not in seen:
                stack.append(q)
    return seen


def lines(by, defs, spec_only=True):
    t = 0
    for p in defs:
        f = by.get(p)
        if not f or 'line_lo' not in f:
            continue
        if spec_only and f['mode'] != 'Spec':
            continue
        t += f['line_hi'] - f['line_lo'] + 1
    return t


def summarize(vals):
    if not vals:
        return 'n=0'
    v = sorted(vals)
    q = lambda x: v[min(len(v) - 1, int(x * (len(v) - 1) + 0.5))]
    return (f'n={len(v)} min={v[0]} p25={q(.25)} median={q(.5)} p75={q(.75)} '
            f'p90={q(.9)} max={v[-1]} mean={statistics.mean(v):.1f}')


def run(by, goal_pred, layer_of, label, show_top=15):
    goals = [f for p, f in by.items()
             if f['mode'] == 'Exec' and goal_pred(f) and not f['external_body'] and f.get('has_body')]
    goals.sort(key=lambda f: f['path'])
    rows = []
    fan1 = Counter()
    fan2 = Counter()
    for g in goals:
        d1 = {p for p in contract(g) if crate(p)}
        c1 = closure(by, d1, True)
        c1o = closure(by, d1, True, stop_opaque=True)
        body = set(g['sections'].get('body', []))
        d2 = d1 | {p for p in body if crate(p)}
        c2 = closure(by, d2, True)
        mods2 = {by[p]['module'] for p in c2 if p in by}
        mods2 |= {g['module']}
        fan1.update(c1)
        fan2.update(c2)
        lay1 = Counter(layer_of(by[p]) for p in c1 if p in by)
        rows.append({
            'goal': g['path'], 'module': g['module'], 'has_contract': bool(d1),
            'm1_direct': len(d1), 'm1_closure': len(c1), 'm1_closure_opaque_stop': len(c1o),
            'm1_closure_spec_lines': lines(by, c1),
            'm1_layers': dict(lay1),
            'm2_direct': len(d2), 'm2_closure': len(c2), 'm2_modules': len(mods2),
            'm2_other_modules': len(mods2 - {g['module']}),
            'touches_log': any(layer_of(by[p]) in ('log', 'glue') for p in c1 if p in by),
        })
    print(f'\n=== {label}: {len(goals)} goals')
    if not goals:
        return rows, fan1, fan2, goals
    for key in ('m1_direct', 'm1_closure', 'm1_closure_opaque_stop', 'm1_closure_spec_lines',
                'm2_direct', 'm2_closure', 'm2_modules', 'm2_other_modules'):
        print(f'  {key:26s} {summarize([r[key] for r in rows])}')
    wc = [r for r in rows if r['has_contract']]
    print(f'  goals with a contract: {len(wc)}; touching log/glue in M1: '
          f'{sum(r["touches_log"] for r in rows)}')
    for sub, rs in (('with contract', wc), ('touching log/glue', [r for r in rows if r['touches_log']]),
                    ('not touching log/glue, with contract', [r for r in wc if not r['touches_log']])):
        if rs:
            print(f'  [{sub}] m1_closure {summarize([r["m1_closure"] for r in rs])}')
            print(f'  [{sub}] m2_closure {summarize([r["m2_closure"] for r in rs])}')
    # layer mix in M1 closures
    lay = Counter()
    for r in rows:
        for k, v in r['m1_layers'].items():
            lay[k] += v
    print('  M1 closure layer mix (summed over goals):', dict(lay.most_common()))
    # fan-in
    n = len(goals)
    print(f'  M3 fan-in (M1): definitions by share of goals whose statement depends on them (top {show_top}):')
    for p, c in fan1.most_common(show_top):
        print(f'    {c:4d}/{n} ({100*c/n:5.1f}%)  [{layer_of(by[p]) if p in by else "?"}] {p}')
    dist = Counter()
    for p, c in fan1.items():
        frac = c / n
        b = '>=50%' if frac >= .5 else '25-50%' if frac >= .25 else '10-25%' if frac >= .1 else '<10%'
        dist[(layer_of(by[p]) if p in by else '?', b)] += 1
    print('  M3 fan-in buckets (layer, share of goals) -> #definitions:', dict(sorted(dist.items())))
    return rows, fan1, fan2, goals


if __name__ == '__main__':
    pass
