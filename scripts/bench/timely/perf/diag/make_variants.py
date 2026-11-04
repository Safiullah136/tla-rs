#!/usr/bin/env python3
"""[perf diagnostic] Variants of a built fork (make_fork.sh) that undo one port cost each, to attribute the fork's extra
work (docs/ghost-log/timely/perf.md §6.5). Not the port: each variant changes code the verifier checks.

  ms   Subgraph::propagate_pointstamps hands the emptied `maybe_shutdown` buffer back after its loop (the original's
       `drain(..)` keeps the capacity; the port's swap with a fresh Vec allocates, grows and frees it every call)
  sv   the shim `SmallVec` replaced by the smallvec crate behind the same interface (smallvec_crate.rs)
  sv2  both

Usage: make_variants.py FORK_TIMELY OUT   (then, per variant, `cargo build --release --examples -p timely` in
OUT/VARIANT/timely with fork/env.sh, one CARGO_TARGET_DIR per variant)
"""
import os, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def ms(tree):
    p = os.path.join(tree, 'timely/src/ports/timely/progress/subgraph.rs')
    s = open(p).read()
    anchor = '        // Extract child zero frontier changes and report as internal capability changes.\n'
    assert s.count(anchor) == 1 and s.count('core::mem::swap(&mut self.maybe_shutdown, &mut maybe_shutdown);') == 1
    s = s.replace(anchor, '        // [perf diagnostic] hand the emptied buffer back, as drain(..) keeps its capacity\n'
                          '        maybe_shutdown.clear();\n'
                          '        core::mem::swap(&mut self.maybe_shutdown, &mut maybe_shutdown);\n\n' + anchor)
    open(p, 'w').write(s)


def sv(tree):
    p = os.path.join(tree, 'timely/src/ports/timely/shims.rs')
    s = open(p).read()
    i = s.index('pub mod smallvec {')
    j = s.rindex('\n// ---', 0, s.index('// itertools (T14)'))
    s = s[:i] + open(os.path.join(HERE, 'smallvec_crate.rs')).read() + s[j:]
    open(p, 'w').write(s)


def main():
    fork, out = sys.argv[1], sys.argv[2]
    for v, steps in (('ms', [ms]), ('sv', [sv]), ('sv2', [ms, sv])):
        dst = os.path.join(out, v, 'timely')
        if os.path.exists(dst): shutil.rmtree(dst)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        subprocess.check_call(['rsync', '-a', '--exclude', 'target', fork.rstrip('/') + '/', dst + '/'])
        for f in steps: f(dst)
        print(v, dst)


if __name__ == '__main__':
    main()
