#!/usr/bin/env python3
"""Copy TiKV .rs sources into OUT with test-only items blanked (line numbers kept).

Blanked: items carrying #[cfg(test)], #[cfg(any(test, feature = "testexport"))],
#[cfg(feature = "testexport")], #[cfg(any(test, feature = "failpoints"))]; files that are
declared as modules under such an attribute (`#[cfg(test)] mod foo;`).
Skipped entirely: tests/, benches/, components/test_*, fuzz/, examples/.
Usage: strip_tests.py SRC OUT
"""
import os
import re
import sys

SRC, OUT = sys.argv[1], sys.argv[2]
TEST_ATTR = re.compile(
    r'#\[cfg\((test|any\(test,\s*feature\s*=\s*"(testexport|failpoints)"\)|feature\s*=\s*"testexport")\)\]'
)


def find_item_end(text, pos):
    """From pos (just after the attribute), find the end of the item: either the matching
    closing brace of the first top-level '{', or the first ';' before any '{'."""
    i, n = pos, len(text)
    depth = 0
    started = False
    while i < n:
        c = text[i]
        # comments
        if text.startswith('//', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
            continue
        if text.startswith('/*', i):
            j = text.find('*/', i + 2)
            i = n if j < 0 else j + 2
            continue
        # raw strings r#"..."#
        m = re.match(r'r(#+)"', text[i:i + 10])
        if m and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == '_')):
            close = '"' + m.group(1)
            j = text.find(close, i + len(m.group(0)))
            i = n if j < 0 else j + len(close)
            continue
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                if text[j] == '\\':
                    j += 1
                j += 1
            i = j + 1
            continue
        if c == "'":
            # char literal vs lifetime
            m2 = re.match(r"'(\\.|[^\\'])'", text[i:i + 4]) or re.match(r"'\\u\{[0-9a-fA-F]+\}'", text[i:i + 12])
            if m2:
                i += len(m2.group(0))
                continue
            i += 1
            continue
        if c == '#' and not started and text.startswith('#[', i):
            # another attribute, skip it
            d = 0
            j = i + 1
            while j < n:
                if text[j] == '[':
                    d += 1
                elif text[j] == ']':
                    d -= 1
                    if d == 0:
                        break
                j += 1
            i = j + 1
            continue
        if c == '{':
            depth += 1
            started = True
        elif c == '}':
            depth -= 1
            if started and depth == 0:
                return i + 1
        elif c == ';' and not started:
            return i + 1
        i += 1
    return n


KEYWORD = re.compile(r'(pub(\([^)]*\))?\s+)?(unsafe\s+|async\s+|const\s+|extern\s+"[^"]*"\s+)*'
                     r'(mod|fn|impl|struct|enum|trait|const|static|use|extern|type|macro_rules!|let|if|for|while|match|loop|union)\b|\{')
FIELD = re.compile(r'(pub(\([^)]*\))?\s+)?[a-z_][a-z0-9_]*\s*:(?!:)')


def skip_ws_attrs(text, i):
    n = len(text)
    while i < n:
        if text[i].isspace():
            i += 1
        elif text.startswith('//', i):
            j = text.find('\n', i)
            i = n if j < 0 else j + 1
        elif text.startswith('/*', i):
            j = text.find('*/', i + 2)
            i = n if j < 0 else j + 2
        elif text.startswith('#[', i):
            d = 0
            while i < n:
                if text[i] == '[':
                    d += 1
                elif text[i] == ']':
                    d -= 1
                    if d == 0:
                        break
                i += 1
            i += 1
        else:
            break
    return i


def find_expr_end(text, pos):
    """Field / enum variant / match arm / expression statement: end at a depth-0 ',' or ';'
    (inclusive), at an unmatched closing bracket (exclusive), or after a depth-0 block that
    follows '=>'."""
    i, n, depth, arrow = pos, len(text), 0, False
    while i < n:
        c = text[i]
        if text.startswith('//', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
            continue
        if text.startswith('/*', i):
            j = text.find('*/', i + 2)
            i = n if j < 0 else j + 2
            continue
        if c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                if text[j] == '\\':
                    j += 1
                j += 1
            i = j + 1
            continue
        if c == "'":
            m2 = re.match(r"'(\\.|[^\\'])'", text[i:i + 4])
            i += len(m2.group(0)) if m2 else 1
            continue
        if text.startswith('=>', i) and depth == 0:
            arrow = True
            i += 2
            continue
        if c in '([{':
            depth += 1
        elif c in ')]}':
            depth -= 1
            if depth < 0:
                return i
            if depth == 0 and c == '}' and arrow:
                j = i + 1
                while j < n and text[j] in ' \t':
                    j += 1
                return j + 1 if j < n and text[j] == ',' else i + 1
        elif c in ',;' and depth == 0:
            return i + 1
        i += 1
    return n


def strip(text):
    out = list(text)
    test_mods = []
    for m in TEST_ATTR.finditer(text):
        start = m.start()
        k = skip_ws_attrs(text, m.end())
        if FIELD.match(text, k) or not KEYWORD.match(text, k):
            end = find_expr_end(text, k)
        else:
            end = find_item_end(text, m.end())
        seg = text[m.end():end]
        mm = re.match(r'\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z0-9_]+)\s*;', seg)
        if mm:
            test_mods.append(mm.group(1))
        for k in range(start, end):
            if out[k] != '\n':
                out[k] = ' '
    return ''.join(out), test_mods


def skip_dir(rel):
    parts = rel.split(os.sep)
    if any(p in ('tests', 'benches', 'fuzz', 'examples', 'target', '.git') for p in parts):
        return True
    if len(parts) >= 2 and parts[0] == 'components' and parts[1].startswith('test_'):
        return True
    if len(parts) >= 2 and parts[0] == 'components' and parts[1] in ('engine_traits_tests', 'engine_test'):
        return True
    return False


excluded_files = set()
results = {}
for root, dirs, files in os.walk(SRC):
    rel = os.path.relpath(root, SRC)
    if rel != '.' and skip_dir(rel):
        dirs[:] = []
        continue
    for f in files:
        if not f.endswith('.rs'):
            continue
        p = os.path.join(root, f)
        with open(p, encoding='utf-8', errors='replace') as fh:
            text = fh.read()
        stripped, mods = strip(text)
        results[p] = stripped
        for mod in mods:
            # mod foo; -> foo.rs or foo/mod.rs relative to the declaring file's dir
            base = root if f in ('mod.rs', 'lib.rs', 'main.rs') else os.path.join(root, f[:-3])
            excluded_files.add(os.path.join(base, mod + '.rs'))
            excluded_files.add(os.path.join(base, mod, 'mod.rs'))
            excluded_files.add(os.path.join(base, mod))

for p, stripped in results.items():
    if p in excluded_files or any(p.startswith(d + os.sep) for d in excluded_files):
        continue
    rel = os.path.relpath(p, SRC)
    dst = os.path.join(OUT, rel)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, 'w', encoding='utf-8') as fh:
        fh.write(stripped)

with open(os.path.join(OUT, '.excluded_test_module_files'), 'w') as fh:
    for e in sorted(excluded_files):
        if os.path.exists(e):
            fh.write(os.path.relpath(e, SRC) + '\n')
