#!/usr/bin/env python3
"""Seed src/ports/quinn/ from the pinned quinn-proto (third_party/quinn.lock), docs/ghost-log/quinn/port-audit.md.

The only edits applied, each counted and printed (the counts go into the diff-1 ledger):

  T9-import   import re-anchoring: quinn-proto's crate root is `crate::ports::quinn` here; the external crates the
              files use (`bytes`, `rustc_hash`, `tinyvec`) go to the port's shims (src/ports/quinn/shims.rs).
  QT1         `tracing` imports dropped: the port root defines `trace!`, `debug!` and `error!` as no-ops (the
              pinned quinn-proto compiles them to nothing unless a subscriber is installed; nothing in the stream
              core depends on them).
  QT2         `thiserror::Error` derives dropped; the `Display` and `std::error::Error` impls they generated are
              written out from the same `#[error(...)]` messages into errors_fmt.rs (kept outside `verus!`, like T8).
  NT4         not carried: a file's `#[cfg(test)] mod tests` (quinn's own tests run on the fork).

Whole files (CORE and SUPPORT) are carried minus their tests. Partial files (PARTS) carry the listed line ranges,
verbatim, under a header of their own (the original header imports modules that are not part of the port); each
range is checked against the text its first line must have at the pin.

Usage: scripts/port_seed_quinn.py [--force]
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = os.path.join(ROOT, "third_party/quinn/quinn-proto/src")
PORT = os.path.join(ROOT, "src/ports/quinn")
ANCHOR = "crate::ports::quinn"
SHIMS = ANCHOR + "::shims"

# the stream core (roadmap §2)
CORE = {
    "connection/streams/state.rs": "connection/streams/state.rs",
    "connection/streams/mod.rs": "connection/streams/mod.rs",
    "connection/streams/recv.rs": "connection/streams/recv.rs",
    "connection/streams/send.rs": "connection/streams/send.rs",
    "connection/assembler.rs": "connection/assembler.rs",
    "connection/send_buffer.rs": "connection/send_buffer.rs",
    "range_set/btree_range_set.rs": "range_set/btree_range_set.rs",
}
# whole support files the core reaches (trusted surface: the codec's primitives and the error type)
SUPPORT = {
    "varint.rs": "varint.rs",
    "coding.rs": "coding.rs",
    "transport_error.rs": "transport_error.rs",
}
# partial support files: (origin, port file, header, [(first, last, first-line text)])
PARTS = [
    ("lib.rs", "lib_items.rs",
     "// [port, seeded] quinn-proto `src/lib.rs`: `Side`, `Dir`, `StreamId` and `MAX_STREAM_COUNT`, verbatim. Included\n"
     "// into the port root (`mod.rs`), so that crate-private items keep the visibility they have at quinn's root.\n"
     "use std::{fmt, ops};\n",
     [(171, 304, "/// Whether an endpoint was the initiator of a connection"),
      (336, 337, "/// Maximum number of streams that can be uniquely identified by a stream ID")]),
    ("frame.rs", "frame.rs",
     "//! [port, seeded] quinn-proto `src/frame.rs`: the frame types and the stream-layer frames the core writes,\n"
     "//! verbatim (the parser and the other frames stay in quinn).\n"
     "use std::{fmt, ops::{Range, RangeInclusive}};\n\n"
     "use " + SHIMS + "::bytes::{Buf, BufMut, Bytes};\nuse " + SHIMS + "::TinyVec;\n\n"
     "use " + ANCHOR + "::{StreamId, VarInt, coding::{self, BufExt, BufMutExt}};\n",
     [(21, 140, "/// A QUIC frame type"),
      (457, 512, "#[derive(Debug, Clone)]"),
      (838, 876, "#[allow(unreachable_pub)] // fuzzing only")]),
    ("connection/stats.rs", "connection/stats.rs",
     "//! [port, seeded] quinn-proto `src/connection/stats.rs`: `FrameStats`, verbatim (the stream core counts the\n"
     "//! frames it writes; `record` and the other statistics stay in quinn).\n",
     [(29, 58, "/// Number of frames transmitted or received of each frame type")]),
]

counts = {}
def count(k, n=1):
    counts[k] = counts.get(k, 0) + n

errors = []  # (type name, kind, [(variant, field?, message)]) for errors_fmt.rs

def strip_tests(text):
    # the test module, with the doc comment that may precede its `#[cfg(test)]`
    m = re.search(r"\n(///[^\n]*\n)*#\[cfg\(test\)\]\nmod tests? \{", text)
    if m:
        count("NT4 test modules")
        return text[:m.start() + 1]
    return text

def reanchor(text):
    n = 0
    for pat, rep in [
        (r"(?<![:\w])bytes::", SHIMS + "::bytes::"),
        (r"\buse rustc_hash::", "use " + SHIMS + "::"),
        (r"\buse tinyvec::", "use " + SHIMS + "::"),
        (r"\bcrate::", ANCHOR + "::"),
    ]:
        text, k = re.subn(pat, rep, text)
        n += k
    # `crate::ports::quinn::` must not be re-anchored twice
    text = text.replace(ANCHOR + "::ports::quinn::", ANCHOR + "::")
    count("T9-import", n)
    return text

def drop_tracing(text):
    text, k = re.subn(r"^use tracing::[^;]*;\n", "", text, flags=re.M)
    count("QT1 tracing imports", k)
    return text

def drop_thiserror(text, fname):
    text, k = re.subn(r"^use thiserror::Error;\n", "", text, flags=re.M)
    count("QT2 thiserror imports", k)
    lines = text.split("\n")
    out = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^(\s*)#\[derive\((.*)\)\]\s*$", line)
        if m and re.search(r"\bError\b", m.group(2)):
            derives = [d.strip() for d in m.group(2).split(",") if d.strip() != "Error"]
            out.append("%s#[derive(%s)]" % (m.group(1), ", ".join(derives)))
            count("QT2 derives")
            # struct-level message, then the item, then (enums) variant messages
            j = i + 1
            msg = None
            item_lines = []
            while j < len(lines):
                mm = re.match(r'^\s*#\[error\((".*")\)\]\s*$', lines[j])
                if mm:
                    msg = mm.group(1)
                    count("QT2 error attributes")
                    j += 1
                    continue
                break
            hd = lines[j]
            ms = re.match(r"^\s*pub(\([^)]*\))? struct (\w+)", hd)
            me = re.match(r"^\s*pub(\([^)]*\))? enum (\w+)", hd)
            if ms:
                errors.append((ms.group(2), "struct", [(None, None, msg)]))
                i = j
                continue
            if me:
                name = me.group(2)
                variants = []
                out.append(hd)
                j += 1
                pending = None
                while j < len(lines) and not re.match(r"^\s*\}\s*$", lines[j]):
                    l = lines[j]
                    mm = re.match(r'^\s*#\[error\((".*")\)\]\s*$', l)
                    if mm:
                        pending = mm.group(1)
                        count("QT2 error attributes")
                        j += 1
                        continue
                    mv = re.match(r"^\s*(\w+)(\((\w+)\))?,\s*$", l)
                    if mv and pending is not None:
                        variants.append((mv.group(1), mv.group(3), pending))
                        pending = None
                    out.append(l)
                    j += 1
                errors.append((name, "enum", variants))
                i = j
                continue
            raise SystemExit("%s: thiserror derive not followed by a struct or enum at line %d" % (fname, i + 1))
        out.append(line)
        i += 1
    return "\n".join(out)

def header(src):
    return "// [port, seeded] quinn-proto `src/%s` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.\n" % src

def write(dst, text, force):
    path = os.path.join(PORT, dst)
    if os.path.exists(path) and not force:
        print("exists, kept:", dst)
        return
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w").write(text)
    print("seeded:", dst)

def seed_whole(src, dst, force):
    text = open(os.path.join(ORIG, src)).read()
    text = strip_tests(text)
    text = drop_tracing(text)
    text = drop_thiserror(text, src)
    text = reanchor(text)
    write(dst, header(src) + text, force)

def seed_parts(src, dst, head, ranges, force):
    lines = open(os.path.join(ORIG, src)).read().split("\n")
    body = []
    for first, last, expect in ranges:
        got = lines[first - 1]
        if got.strip() != expect.strip():
            raise SystemExit("%s:%d is %r, expected %r: the pin moved?" % (src, first, got, expect))
        body.append("// ---- %s lines %d-%d\n" % (src, first, last) + "\n".join(lines[first - 1:last]))
        count("parts: lines carried", last - first + 1)
    text = drop_thiserror("\n\n".join(body) + "\n", src)
    text = reanchor(text)
    write(dst, header(src) + head + "\n" + text, force)

def errors_fmt(force):
    out = ["//! [port, QT2] The `Display` and `std::error::Error` impls that quinn-proto derives with `thiserror`,",
           "//! written out from the same `#[error(...)]` messages by scripts/port_seed_quinn.py. Outside `verus!` (T8).",
           "use std::fmt;", "",
           "use " + ANCHOR + "::connection::streams::{ClosedStream, FinishError, ReadError, ReadableError, WriteError};",
           "use " + ANCHOR + "::coding::UnexpectedEnd;",
           "use " + ANCHOR + "::varint::VarIntBoundsExceeded;", ""]
    for name, kind, variants in errors:
        out.append("impl fmt::Display for %s {" % name)
        out.append("    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {")
        if kind == "struct":
            out.append("        f.write_str(%s)" % variants[0][2])
        else:
            out.append("        match self {")
            for v, field, msg in variants:
                if field:
                    out.append("            Self::%s(x0) => write!(f, %s, x0)," % (v, msg.replace("{0}", "{}")))
                else:
                    out.append("            Self::%s => f.write_str(%s)," % (v, msg))
            out.append("        }")
        out.append("    }")
        out.append("}")
        out.append("")
        out.append("impl std::error::Error for %s {}" % name)
        out.append("")
    write("errors_fmt.rs", "\n".join(out), force)

def main():
    force = "--force" in sys.argv
    for src, dst in CORE.items():
        seed_whole(src, dst, force)
    for src, dst in SUPPORT.items():
        seed_whole(src, dst, force)
    for src, dst, head, ranges in PARTS:
        seed_parts(src, dst, head, ranges, force)
    errors_fmt(force)
    for k in sorted(counts):
        print("%-24s %d" % (k, counts[k]))

if __name__ == "__main__":
    main()
