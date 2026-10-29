#!/usr/bin/env python3
"""Seed src/ports/kad/<file> from the pinned rust-libp2p `protocols/kad/src` (K1).

The ONLY edits applied are mechanical and counted:
  (1) import re-anchoring: `crate::` -> `crate::ports::kad::`, and every external crate the kad crate
      depends on -> `crate::ports::kad::shims::<crate>::` (the port lives inside a larger crate that
      links no external crates; the shims stand in for them at K1, and the K5 fork uses the real ones);
  (2) dropping proc-macro attributes no shim can supply: the `thiserror::Error` derive with its
      `#[error(..)]` attributes, `#[tracing::instrument(..)]`, and prost's `Message` / `Enumeration` /
      `Oneof` derives with their `#[prost(..)]` attributes in the generated protobuf types.
Every rewritten or dropped line is counted and printed; the counts go into the diff-1 ledger
(docs/ghost-log/libp2p/port-audit.md) under T9-import and T9-derive. `lib.rs` becomes `mod.rs`.
`behaviour/test.rs` is carried because `behaviour.rs` declares it unconditionally; its contents are
`#![cfg(test)]` and never compiled.

Usage: scripts/port_seed_kad.py [file ...] [--force]   (default: all mapped files)
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = os.path.join(ROOT, "third_party/rust-libp2p/protocols/kad/src")
PORT = os.path.join(ROOT, "src/ports/kad")
ANCHOR = "crate::ports::kad"
SHIMS = ANCHOR + "::shims"

FILES = [
    "lib.rs", "addresses.rs", "behaviour.rs", "behaviour/test.rs", "bootstrap.rs", "handler.rs", "jobs.rs",
    "kbucket.rs", "kbucket/bucket.rs", "kbucket/entry.rs", "kbucket/key.rs",
    "protocol.rs", "query.rs", "query/peers.rs", "query/peers/closest.rs",
    "query/peers/closest/disjoint.rs", "query/peers/fixed.rs",
    "record.rs", "record/store.rs", "record/store/memory.rs",
    "generated/mod.rs", "generated/dht.pb.rs",
]

CRATES = ["libp2p_core", "libp2p_swarm", "libp2p_identity", "futures_timer", "futures_bounded", "futures",
          "prost_codec", "web_time", "rand",
          "smallvec", "fnv", "either", "bytes", "sha2", "uint", "asynchronous_codec", "quick_protobuf_codec",
          "quick_protobuf", "thiserror", "tracing", "serde", "prost"]

RULES = [(re.compile(r"\bcrate::(?!ports::kad)"), ANCHOR + "::", "crate-root re-anchor")]
for c in CRATES:
    # `::prost::x` and `prost::x` paths; not a path already under the shims, nor a field or a binding
    RULES.append((re.compile(r"(?<![\w:])(?:::)?" + c + r"(?=::)"), SHIMS + "::" + c, c + " -> shim"))

DERIVE = re.compile(r"#\[derive\(([^)]*)\)\]")
DROP_DERIVES = {"Error", "thiserror::Error", "::prost::Enumeration", "prost::Enumeration", "::prost::Oneof",
                "prost::Oneof"}
# prost's `Message` derive also implements `Default` and `Debug`, which the kad crate uses; the
# replacement keeps exactly those two (the encoding itself is the codec shim's, KG7)
REPLACE_DERIVES = {"::prost::Message": ["Default", "Debug"], "prost::Message": ["Default", "Debug"]}
MULTILINE_DERIVE = re.compile(r"#\[derive\(\s*\n([^)]*?)\)\]", re.S)
DROP_ATTR = re.compile(r"^\s*#\[(error|prost|tracing::instrument)\(.*\)\]\s*$")


def header(orig):
    if orig == "generated/mod.rs":  # included with include!(..): inner doc comments are not allowed there
        return (f"// Port of rust-libp2p `protocols/kad/src/{orig}` (pinned: third_party/libp2p-kad.lock).\n"
                f"// Seeded verbatim by scripts/port_seed_kad.py.\n\n")
    return (f"//! Port of rust-libp2p `protocols/kad/src/{orig}` (pinned: third_party/libp2p-kad.lock).\n"
            f"//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro\n"
            f"//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.\n\n")


def strip_derives(line, counts):
    m = DERIVE.search(line)
    if not m:
        return line
    items = [x.strip() for x in m.group(1).split(",") if x.strip()]
    kept = []
    for x in items:
        if x in DROP_DERIVES:
            continue
        kept.extend(REPLACE_DERIVES.get(x, [x]))
    if len(kept) == len(items):
        return line
    counts["proc-macro derive dropped"] = counts.get("proc-macro derive dropped", 0) + 1
    if kept:
        return line[:m.start()] + "#[derive(" + ", ".join(kept) + ")]" + line[m.end():]
    return line[:m.start()] + line[m.end():]


def seed(name, force):
    src = os.path.join(ORIG, name)
    dst = os.path.join(PORT, "mod.rs" if name == "lib.rs" else name)
    if os.path.exists(dst) and not force:
        print(f"{name}: exists, skipped (use --force)")
        return
    counts, out = {}, []
    text = open(src).read()
    # a derive list spread over several lines is joined into one line first, so it is filtered too
    n_multi = len(MULTILINE_DERIVE.findall(text))
    if n_multi:
        text = MULTILINE_DERIVE.sub(lambda m: "#[derive(" + " ".join(m.group(1).split()) + ")]", text)
        counts["multi-line derive joined"] = n_multi
    for line in text.splitlines(keepends=True):
        if DROP_ATTR.match(line):
            tag = "#[" + DROP_ATTR.match(line).group(1) + "] attribute dropped"
            counts[tag] = counts.get(tag, 0) + 1
            continue
        new = strip_derives(line, counts)
        for rx, rep, tag in RULES:
            n = len(rx.findall(new))
            if n:
                new = rx.sub(rep, new)
                counts[tag] = counts.get(tag, 0) + n
        if name == "lib.rs" and line.startswith("mod addresses;"):
            # the shims stand in for the external crates; one declaration added to the crate root
            out.append("// [port, T9-import] the external crates the kad crate links, as shims "
                       "(docs/ghost-log/libp2p/port-audit.md §3)\npub(crate) mod shims;\n")
            counts["shims module declared"] = 1
        out.append(new)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(header(name))
        f.writelines(out)
    total = sum(counts.values())
    detail = ", ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
    print(f"{name}: {len(out)} lines, {total} rewrites ({detail})")


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    force = "--force" in sys.argv
    for f in (args or FILES):
        seed(f, force)
