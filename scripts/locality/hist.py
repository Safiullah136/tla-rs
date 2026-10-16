#!/usr/bin/env python3
"""Historical change propagation: for every commit touching a port directory,
which functions (in which files, of which kind) had lines changed.

Function extents come from a brace-depth scan of each file version (strings,
chars and comments skipped). A function starts at its `fn` header line and ends
at the last line where the brace depth returns to the header's depth before the
next item at that depth. Changed lines outside any function count as 'other'.

Usage: hist.py REPO PORT_DIR GLUE_NAMES(comma) OUT.json
"""
import json
import re
import subprocess
import sys
from collections import defaultdict

FN_RE = re.compile(r'^\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?(?:(?:open|closed|uninterp|broadcast|const|unsafe|async|extern\s+"[^"]*")\s+)*(spec\s+|proof\s+|exec\s+)?(?:(?:open|closed|uninterp|broadcast)\s+)*fn\s+([A-Za-z_][A-Za-z0-9_]*)')
ITEM_RE = re.compile(r'^\s*(?:#\[|///|pub\b|fn\b|impl\b|struct\b|enum\b|const\b|mod\b|trait\b|type\b|use\b|spec\b|proof\b|exec\b|open\b|closed\b|broadcast\b|uninterp\b|global\b|verus!|macro_rules!)')


def git(repo, *args):
    return subprocess.run(['git', '-C', repo] + list(args), capture_output=True, text=True,
                          errors='replace').stdout


def depth_per_line(text):
    """Return (depth at line start, depth at line end) for each line, skipping
    comments, strings and char literals."""
    starts, ends, opens = [], [], []
    cur_opens = 0
    depth = 0
    i = 0
    n = len(text)
    line_start_depth = 0
    in_block = 0
    in_str = False
    raw_hashes = None
    starts.append(0)
    while i < n:
        c = text[i]
        if c == '\n':
            ends.append(depth)
            opens.append(cur_opens)
            cur_opens = 0
            starts.append(depth)
            i += 1
            continue
        if in_block:
            if text.startswith('*/', i):
                in_block -= 1
                i += 2
            elif text.startswith('/*', i):
                in_block += 1
                i += 2
            else:
                i += 1
            continue
        if in_str:
            if raw_hashes is not None:
                if c == '"' and text.startswith('#' * raw_hashes, i + 1):
                    in_str = False
                    i += 1 + raw_hashes
                    raw_hashes = None
                    continue
                i += 1
                continue
            if c == '\\' and i + 1 < n and text[i + 1] != '\n':
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if text.startswith('//', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
            continue
        if text.startswith('/*', i):
            in_block = 1
            i += 2
            continue
        m = re.match(r'r(#*)"', text[i:i + 12])
        if m and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == '_')):
            raw_hashes = len(m.group(1))
            in_str = True
            i += len(m.group(0))
            continue
        if c == '"':
            in_str = True
            i += 1
            continue
        if c == "'":
            m = re.match(r"'(?:\\.|\\u\{[0-9a-fA-F]+\}|[^\\'\n])'", text[i:i + 12])
            if m:
                i += len(m.group(0))
                continue
            i += 1
            continue
        if c == '{':
            depth += 1
            cur_opens += 1
        elif c == '}':
            depth -= 1
        i += 1
    ends.append(depth)
    opens.append(cur_opens)
    return starts, ends, opens


def functions(text):
    """List of dicts: name, kind, lo, hi (1-based lines), ctx (enclosing impl header)."""
    lines = text.split('\n')
    starts, ends, opens = depth_per_line(text)
    out = []
    ctx_stack = []  # (depth, header)
    for idx, line in enumerate(lines):
        d = starts[idx] if idx < len(starts) else 0
        while ctx_stack and ctx_stack[-1][0] >= d + 1 and d < ctx_stack[-1][0]:
            ctx_stack.pop()
        s = line.strip()
        if (s.startswith('impl') or s.startswith('pub trait') or s.startswith('trait')) and '{' in line:
            ctx_stack.append((d + 1, re.sub(r'\s+', ' ', s.split('{')[0]).strip()))
        m = FN_RE.match(line)
        if not m or line.lstrip().startswith('//'):
            continue
        kind = (m.group(1) or 'exec ').strip()
        name = m.group(2)
        # find end: scan forward; the function ends at the last line where depth
        # returns to d before the next item at depth d (or the parent closes)
        hi = idx
        opened = False
        j = idx
        while j < len(lines):
            dj_start = starts[j]
            if j > idx and dj_start == d and ITEM_RE.match(lines[j]) and opened:
                break
            if j > idx and dj_start < d:
                break
            if ends[j] > d or starts[j] > d or opens[j] > 0:
                opened = True
            if ends[j] == d and opened and lines[j].strip() and not lines[j].strip().startswith('//'):
                hi = j
            if j > idx and dj_start == d and ITEM_RE.match(lines[j]) and not opened and FN_RE.match(lines[j]):
                break
            j += 1
        ctx = ctx_stack[-1][1] if ctx_stack else ''
        out.append({'name': name, 'kind': kind, 'lo': idx + 1, 'hi': hi + 1, 'ctx': ctx})
    return out


HUNK = re.compile(r'^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@')


def hunks(repo, parent, commit, path):
    diff = git(repo, 'diff', '-U0', parent, commit, '--', path)
    out = []
    for line in diff.split('\n'):
        m = HUNK.match(line)
        if m:
            a, b = int(m.group(1)), int(m.group(2) or 1)
            c, d = int(m.group(3)), int(m.group(4) or 1)
            out.append((a, b, c, d))
    return out


def touched(fns, lo, hi):
    return [f for f in fns if not (f['hi'] < lo or f['lo'] > hi)]


def main():
    repo, port_dir, glue, out = sys.argv[1], sys.argv[2], set(sys.argv[3].split(',')), sys.argv[4]
    ref = sys.argv[5] if len(sys.argv) > 5 else 'HEAD'

    def is_glue(path):
        base = path.rsplit('/', 1)[-1][:-3]
        return base in glue or any(g.endswith('/') and g in path for g in glue)
    commits = git(repo, 'log', '--reverse', '--format=%H %s', ref, '--', port_dir).strip().split('\n')
    result = []
    for line in commits:
        sha, subj = line.split(' ', 1)
        parent = git(repo, 'rev-parse', sha + '^').strip()
        files = [f for f in git(repo, 'diff', '--name-only', parent, sha, '--', port_dir).split('\n')
                 if f.endswith('.rs')]
        rec = {'sha': sha[:8], 'subject': subj[:100], 'files': {}, 'touched': [], 'other_lines': 0}
        # exec-fn census at this version
        census = defaultdict(int)
        for f in git(repo, 'ls-tree', '-r', '--name-only', sha, '--', port_dir).split('\n'):
            if not f.endswith('.rs'):
                continue
            grp = 'glue' if is_glue(f) else 'port'
            for fn in functions(git(repo, 'show', f'{sha}:{f}')):
                census[(grp, fn['kind'])] += 1
        rec['census'] = {f'{k[0]}:{k[1]}': v for k, v in census.items()}
        for f in files:
            grp = 'glue' if is_glue(f) else 'port'
            new_text = git(repo, 'show', f'{sha}:{f}')
            old_text = git(repo, 'show', f'{parent}:{f}')
            new_fns = functions(new_text) if new_text else []
            old_fns = functions(old_text) if old_text else []
            seen = set()
            other = 0
            for a, b, c, d in hunks(repo, parent, sha, f):
                hit = []
                if d > 0:
                    hit += touched(new_fns, c, c + d - 1)
                if b > 0:
                    hit += touched(old_fns, a, a + b - 1)
                if not hit:
                    other += max(b, d)
                for fn in hit:
                    key = (f, fn['ctx'], fn['name'], fn['kind'])
                    if key not in seen:
                        seen.add(key)
                        rec['touched'].append({'file': f, 'group': grp, 'ctx': fn['ctx'],
                                               'name': fn['name'], 'kind': fn['kind']})
            rec['other_lines'] += other
            rec['files'][f] = grp
        result.append(rec)
        n_exec = sum(1 for t in rec['touched'] if t['group'] == 'port' and t['kind'] == 'exec')
        n_glue = sum(1 for t in rec['touched'] if t['group'] == 'glue')
        print(f"{rec['sha']} port-exec={n_exec:4d} port-spec/proof="
              f"{sum(1 for t in rec['touched'] if t['group']=='port' and t['kind']!='exec'):4d} "
              f"glue={n_glue:4d} | census port-exec={census[('port','exec')]} | {subj[:70]}")
    json.dump(result, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
