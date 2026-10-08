"""[K5 fork] Restore the `thiserror::Error` derives and their `#[error(..)]` attributes the seed dropped
(port_seed_kad.py, T9-derive): each type the original derives `Error` on is copied back from the original, whole,
over the port's definition of the same type. Usage: fork_derives.py ORIG_SRC PORT_SRC FILE..."""
import sys, re
orig, port, files = sys.argv[1], sys.argv[2], sys.argv[3:]

def item_span(s, name):
    m = re.search(r"^[ \t]*pub(?:\([^)]*\))?\s+(?:enum|struct)\s+%s\b[^\n]*\{" % re.escape(name), s, re.M)
    if not m: return None
    start = m.start()
    # back up over the attributes and doc comments right above
    lines_before = s[:start].split("\n")
    k = len(lines_before) - 1
    while k > 0 and re.match(r"^\s*(#\[|///|//!)", lines_before[k - 1]): k -= 1
    start = len("\n".join(lines_before[:k])) + (1 if k > 0 else 0)
    j = m.end(); depth = 1
    while depth:
        c = s[j]; depth += (c == '{') - (c == '}'); j += 1
    return start, j

done = []
for f in files:
    o = open(f"{orig}/{f}").read(); p = open(f"{port}/{f}").read()
    names = []
    for m in re.finditer(r"#\[derive\(([^)]*)\)\]", o):
        if not re.search(r"\b(?:thiserror::)?Error\b", m.group(1)): continue
        n = re.search(r"pub(?:\([^)]*\))?\s+(?:enum|struct)\s+(\w+)", o[m.end():m.end() + 2000])
        if n: names.append(n.group(1))
    for name in names:
        so, sp = item_span(o, name), item_span(p, name)
        assert so and sp, (f, name)
        item = o[so[0]:so[1]]
        # [fixes] a variant a fix added (its doc comment says `[fix, KAD-xx]` and gives the error text as
        # `(fork: #[error("..")])`) is kept, with that attribute, before the closing brace
        added = re.findall(r"((?:[ \t]*///[^\n]*\n)+)[ \t]*(\w+),", p[sp[0]:sp[1]])
        for doc, var in added:
            if "[fix," not in doc or re.search(r"\b%s\b" % var, item): continue
            msg = re.search(r'\(fork: (#\[error\(".*?"\)\])\)', doc)
            assert msg, (f, name, var)
            doc = "".join(l + "\n" for l in doc.rstrip("\n").split("\n") if "(fork:" not in l)
            item = item[:item.rstrip().rfind("}")] + "\n" + doc + "    " + msg.group(1) + "\n    " + var + ",\n}"
        p = p[:sp[0]] + item + p[sp[1]:]
        done.append(name)
    open(f"{port}/{f}", "w").write(p)
print("thiserror types restored:", done)
