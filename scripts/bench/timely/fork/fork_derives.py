"""[D5 fork] Restore the serde derives the seed dropped (port_seed_timely.py drops external derive
macros): for each type the original derives Serialize/Deserialize on, add them to the port's
type of the same name. Usage: fork_derives.py ORIG_SRC PORT_DIR"""
import sys, re, os
orig, port = sys.argv[1], sys.argv[2]
want = {}
for root, _, files in os.walk(orig):
    for f in files:
        if not f.endswith(".rs"): continue
        lines = open(os.path.join(root, f)).read().split("\n")
        for i, l in enumerate(lines):
            m = re.search(r"#\[derive\(([^)]*)\)\]", l)
            if not m or not re.search(r"\b(Serialize|Deserialize)\b", m.group(1)): continue
            for k in range(i + 1, min(i + 12, len(lines))):
                n = re.match(r"\s*pub(?:\([^)]*\))?\s+(?:struct|enum)\s+(\w+)", lines[k])
                if n: want[n.group(1)] = True; break
want["Root"] = True
done = []
for root, _, files in os.walk(port):
    for f in files:
        if not f.endswith(".rs"): continue
        p = os.path.join(root, f); lines = open(p).read().split("\n"); changed = False
        for i, l in enumerate(lines):
            n = re.match(r"\s*pub(?:\([^)]*\))?\s+(?:struct|enum)\s+(\w+)", l)
            if not n or n.group(1) not in want: continue
            # the derive line just above (skipping attributes / docs)
            for k in range(i - 1, max(i - 12, -1), -1):
                m = re.search(r"#\[derive\(([^)]*)\)\]", lines[k])
                if m:
                    if "Serialize" not in m.group(1):
                        lines[k] = lines[k][:m.end(1)] + ", ::serde::Serialize, ::serde::Deserialize" + lines[k][m.end(1):]
                        changed = True; done.append(n.group(1))
                    break
                if not lines[k].strip().startswith(("#", "//")): 
                    lines.insert(i, re.match(r"\s*", l).group(0) + "#[derive(::serde::Serialize, ::serde::Deserialize)]")
                    changed = True; done.append(n.group(1) + "*"); break
        if changed: open(p, "w").write("\n".join(lines))
print("serde derives restored:", ", ".join(sorted(done)))
