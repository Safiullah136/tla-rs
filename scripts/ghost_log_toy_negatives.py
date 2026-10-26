#!/usr/bin/env python3
"""[A15] Negative controls for the toy service on the ghost-log core.

Each mutation is applied to a scratch copy of `src/` and the toy's modules are
verified there. A control passes when Verus reports a semantic failure (an
assertion, a precondition or a postcondition); a parse or type error, or a
clean run, fails the control. The unmutated tree must verify first.

usage: ghost_log_toy_negatives.py [--verus PATH]
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERUS = os.environ.get('VERUS_BIN', os.path.expanduser('~/.local/verus-shim/verus-1012'))
if '--verus' in sys.argv:
    VERUS = sys.argv[sys.argv.index('--verus') + 1]
MODULES = ['examples::ghost_log_toy::model', 'examples::ghost_log_toy::image',
           'examples::ghost_log_toy::server', 'examples::ghost_log_toy::path']
RESULT = re.compile(r'verification results:: (\d+) verified, (\d+) errors?')
SEMANTIC = re.compile(r'assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied')
TOY = 'src/examples/ghost_log_toy/'

MUTATIONS = [
    ('the snapshot loses the compacted sum', TOY + 'image.rs',
     '        self.sum = result;', '        self.sum = 0;'),
    ('a crash erases the durable image', TOY + 'server.rs',
     '        self.mode = Mode::Down;', '        self.mode = Mode::Down;\n        self.disk = Image::empty();'),
    ('the query answers the opposite', TOY + 'server.rs',
     '        let ok = limit >= length;', '        let ok = limit < length;'),
    ('an acknowledgement for an entry never appended', TOY + 'server.rs',
     '        self.ack(base + 2);', '        self.ack(base + 3);'),
    ('a delivery of a message never transmitted', TOY + 'server.rs',
     '        let m = self.sent[slot];', '        let m = Msg::Ack(99);'),
]


def run(tree):
    cmd = [VERUS, '--crate-type=dylib', 'src/lib.rs', '--triggers-mode', 'silent']
    for m in MODULES:
        cmd += ['--verify-module', m]
    out = subprocess.run(cmd, cwd=tree, capture_output=True, text=True)
    text = out.stdout + out.stderr
    m = RESULT.search(text)
    return (int(m.group(1)), int(m.group(2))) if m else None, text


def main():
    with tempfile.TemporaryDirectory() as tmp:
        base = os.path.join(tmp, 'base')
        shutil.copytree(os.path.join(ROOT, 'src'), os.path.join(base, 'src'))
        res, text = run(base)
        if res is None or res[1] != 0:
            print('the unmutated toy does not verify; aborting')
            print(text[-3000:])
            sys.exit(2)
        print(f'control: {res[0]} verified, 0 errors')
        bad = 0
        for name, path, old, new in MUTATIONS:
            tree = os.path.join(tmp, 'mut')
            if os.path.exists(tree):
                shutil.rmtree(tree)
            shutil.copytree(os.path.join(base, 'src'), os.path.join(tree, 'src'))
            p = os.path.join(tree, path)
            s = open(p).read()
            if s.count(old) != 1:
                print(f'FAIL  {name}: the mutation site is not unique ({s.count(old)})')
                bad = 1
                continue
            open(p, 'w').write(s.replace(old, new))
            res, text = run(tree)
            if res is None:
                print(f'FAIL  {name}: no verification result (a parse or type error?)')
                bad = 1
            elif res[1] == 0:
                print(f'FAIL  {name}: verified ({res[0]} items) despite the mutation')
                bad = 1
            elif not SEMANTIC.search(text):
                print(f'FAIL  {name}: {res[1]} errors, none semantic')
                bad = 1
            else:
                print(f'ok    {name}: rejected ({res[1]} semantic error{"s" if res[1] > 1 else ""})')
        sys.exit(bad)


if __name__ == '__main__':
    main()
