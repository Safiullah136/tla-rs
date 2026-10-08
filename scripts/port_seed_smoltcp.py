#!/usr/bin/env python3
"""Seed src/ports/smoltcp/<file> from the pinned smoltcp original (third_party/smoltcp.lock).

The only edits applied, each counted and printed (the counts go into the diff-1 ledger,
docs/ghost-log/smoltcp/port-audit.md §3):

  T9-import  import re-anchoring: `crate::` is the tla-rs crate here, so smoltcp's crate root
             becomes `crate::ports::smoltcp`; `managed::`, `crate::phy::` and `crate::config::`
             go to the port's shims (src/ports/smoltcp/shims.rs).
  NT3        feature resolution: the port is pinned to one feature set (FEATURES below). A
             `#[cfg(feature = "X")]` line for an enabled X is dropped, so the item it guarded is
             always compiled. Disabled features need no edit: rustc evaluates them against the
             tla-rs crate, where no smoltcp feature is set, so they are off as intended.
  NT4        not carried: the `#[cfg(test)] mod test` tail of a file (smoltcp's own tests run on
             the fork in N6), and, in `wire/tcp.rs`, the packet codec (NG-codec) outside the line
             ranges of KEEP below. `storage/mod.rs` drops the packet buffer it re-exports.

Usage: scripts/port_seed_smoltcp.py [file ...]   (default: all mapped files)
A file that already exists is NOT overwritten unless --force.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = os.path.join(ROOT, "third_party/smoltcp/src")
PORT = os.path.join(ROOT, "src/ports/smoltcp")
ANCHOR = "crate::ports::smoltcp"
SHIMS = ANCHOR + "::shims"

FILES = [
    "socket/tcp.rs",
    "socket/tcp/congestion.rs",
    "socket/tcp/congestion/no_control.rs",
    "socket/tcp/congestion/reno.rs",
    "socket/tcp/congestion/cubic.rs",
    "storage/mod.rs",
    "storage/assembler.rs",
    "storage/ring_buffer.rs",
    "time.rs",
    "rand.rs",
    "wire/tcp.rs",
]

# The pinned feature set (roadmap §5): what `cargo build --no-default-features --features <these>`
# would compile.
FEATURES = {"medium-ip", "proto-ipv4", "proto-ipv6", "socket-tcp", "socket-tcp-reno",
            "socket-tcp-cubic", "socket-tcp-pause-synack", "alloc"}

# wire/tcp.rs: the line ranges carried (1-based, inclusive), each with the text its first line must
# have at the pin. Everything else is the codec (Packet, TcpOption, parse/emit, PrettyPrint).
KEEP = {
    "wire/tcp.rs": [
        (2, 3, "use core::{cmp, fmt, ops};"),
        (7, 84, "use crate::wire::{IpAddress, IpProtocol};"),
        (91, 130, ""),
        (823, 896, ""),
        (993, 1030, ""),
        (1097, 1111, ""),
        (1171, 1193, ""),
    ],
}

RULES = [
    (re.compile(r"\bcrate::phy::"), SHIMS + "::phy::", "T9-import"),
    (re.compile(r"\bcrate::config::"), SHIMS + "::config::", "T9-import"),
    (re.compile(r"\bcrate::(?!ports::smoltcp)"), ANCHOR + "::", "T9-import"),
    (re.compile(r"(?<![:\w])managed::"), SHIMS + "::managed::", "T9-import"),
]

CFG_ENABLED = re.compile(r'^\s*#\[cfg\(feature = "([a-z0-9-]+)"\)\]\s*$')
TEST_TAIL = re.compile(r'^#\[cfg\((test|all\(test, .*\))\)\]\s*$')
STORAGE_DROP = re.compile(r"^(mod packet_buffer;|pub use self::packet_buffer::)")


def header(orig):
    return (f"//! Port of smoltcp `src/{orig}` (pinned: third_party/smoltcp.lock).\n"
            f"//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,\n"
            f"//! test module not carried); every further edit is logged in\n"
            f"//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.\n\n")


def bump(counts, tag, n=1):
    counts[tag] = counts.get(tag, 0) + n


def carried_lines(rel, counts):
    lines = open(os.path.join(ORIG, rel)).read().split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    if rel in KEEP:
        kept = []
        for lo, hi, first in KEEP[rel]:
            if first:
                assert lines[lo - 1] == first, (rel, lo, lines[lo - 1])
            kept.extend(lines[lo - 1:hi])
        bump(counts, "NT4 codec not carried", len(lines) - len(kept))
        lines = kept
    for i, l in enumerate(lines):
        if TEST_TAIL.match(l) and i + 1 < len(lines) and lines[i + 1].startswith("mod test"):
            bump(counts, "NT4 test module not carried", len(lines) - i)
            lines = lines[:i]
            while lines and lines[-1].strip() == "":
                lines.pop()
            break
    return lines


def seed(rel, force):
    dst = os.path.join(PORT, rel)
    if os.path.exists(dst) and not force:
        print(f"{rel}: exists, skipped (use --force)")
        return
    counts = {}
    out = []
    for line in carried_lines(rel, counts):
        m = CFG_ENABLED.match(line)
        if m and m.group(1) in FEATURES:
            bump(counts, "NT3 cfg resolved")
            continue
        if rel == "storage/mod.rs" and STORAGE_DROP.match(line):
            bump(counts, "NT4 packet buffer not carried")
            continue
        for rx, rep, tag in RULES:
            n = len(rx.findall(line))
            if n:
                line = rx.sub(rep, line)
                bump(counts, tag, n)
        out.append(line)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(header(rel))
        f.write("\n".join(out) + "\n")
    detail = ", ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
    print(f"{rel}: {len(out)} lines ({detail})")


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    force = "--force" in sys.argv
    for f in (args or FILES):
        seed(f, force)
