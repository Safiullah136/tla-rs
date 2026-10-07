#!/usr/bin/env python3
"""Seed src/ports/timely/<file> from the pinned timely-dataflow original.

The ONLY edits applied are (1) import re-anchoring (the port lives inside a
larger crate, so `crate::` means something else; the timely modules the port
does not carry -- logging, communication, scheduling, worker -- and the
external crates it depends on -- columnar, columnation, smallvec, serde,
itertools, timely_container, timely_logging -- are redirected to
src/ports/timely/shims.rs), and (2) dropping the derive macros of external
proc-macro crates (`Serialize`, `Deserialize`, `Columnar`) and `#[columnar]`
attributes, which no shim can supply. Every rewritten line is counted and
printed; the counts go into the audit ledger (docs/ghost-log/timely/
port-audit.md) under class T9-import.

Usage: scripts/port_seed_timely.py [module ...]   (default: all mapped modules)
A module that already has body content is NOT overwritten unless --force.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = os.path.join(ROOT, "third_party/timely/timely/src")
PORT = os.path.join(ROOT, "src/ports/timely")
ANCHOR = "crate::ports::timely"
SHIMS = ANCHOR + "::shims"

MODULES = [
    "order.rs",
    "progress/mod.rs", "progress/timestamp.rs", "progress/stamp.rs", "progress/operate.rs",
    "progress/broadcast.rs", "progress/change_batch.rs", "progress/frontier.rs",
    "progress/reachability.rs", "progress/subgraph.rs",
    # [D6] the capability discipline (roadmap D6 against the code)
    "dataflow/channels/mod.rs", "dataflow/channels/pushers/counter.rs",
    "dataflow/channels/pullers/counter.rs", "dataflow/channels/pushers/progress.rs",
    "dataflow/operators/capability.rs", "dataflow/operators/generic/builder_rc.rs",
    "dataflow/operators/generic/handles.rs",
    "dataflow/channels/pushers/mod.rs", "dataflow/channels/pullers/mod.rs",
    "dataflow/channels/pushers/tee.rs", "dataflow/channels/pushers/exchange.rs",
    "dataflow/operators/generic/operator_info.rs", "dataflow/operators/generic/builder_raw.rs",
]

# (regex, replacement, ledger tag). Order matters: specific crate paths before the generic re-anchor.
RULES = [
    (re.compile(r"\bcrate::logging_core::"), SHIMS + "::logging_core::", "logging_core -> shim"),
    (re.compile(r"\bcrate::logging::"), SHIMS + "::logging::", "logging -> shim"),
    (re.compile(r"\bcrate::communication::"), SHIMS + "::communication::", "communication -> shim"),
    (re.compile(r"\bcrate::scheduling::"), SHIMS + "::scheduling::", "scheduling -> shim"),
    (re.compile(r"\bcrate::worker::"), SHIMS + "::worker::", "worker -> shim"),
    (re.compile(r"\bcrate::Bincode\b"), SHIMS + "::Bincode", "Bincode -> shim"),
    (re.compile(r"\bcrate::ExchangeData\b"), SHIMS + "::ExchangeData", "ExchangeData -> shim"),
    (re.compile(r"\bcrate::PartialOrder\b"), ANCHOR + "::order::PartialOrder", "PartialOrder re-anchor"),
    (re.compile(r"\bcrate::(?!ports::timely)"), ANCHOR + "::", "crate-root re-anchor"),
    (re.compile(r"(?<!shims::)\bcolumnar::"), SHIMS + "::columnar::", "columnar -> shim"),
    (re.compile(r"(?<!shims::)\bcolumnation::"), SHIMS + "::columnation::", "columnation -> shim"),
    (re.compile(r"(?<!shims::)\bsmallvec::"), SHIMS + "::smallvec::", "smallvec -> shim"),
    (re.compile(r"(?<!shims::)\bserde::"), SHIMS + "::serde::", "serde -> shim"),
    (re.compile(r"(?<!shims::)\bitertools::"), SHIMS + "::itertools::", "itertools -> shim"),
    (re.compile(r"(?<!shims::)\btimely_container::"), SHIMS + "::timely_container::", "timely_container -> shim"),
    (re.compile(r"(?<!shims::)\btimely_logging::"), SHIMS + "::timely_logging::", "timely_logging -> shim"),
    # [D6] the message encoding's external crates
    (re.compile(r"(?<![\w:])::bincode::"), SHIMS + "::bincode::", "bincode -> shim"),
    (re.compile(r"(?<!shims::)\bbyteorder::"), SHIMS + "::byteorder::", "byteorder -> shim"),
]

DERIVE = re.compile(r"#\[derive\(([^)]*)\)\]")
DROP_DERIVES = {"Serialize", "Deserialize", "Columnar", "columnar::Columnar",
                "serde::Serialize", "serde::Deserialize"}
COLUMNAR_ATTR = re.compile(r"^\s*#\[columnar\(.*\)\]\s*\n")

def header(orig):
    return (f"//! Port of timely-dataflow `timely/src/{orig}` (pinned: third_party/timely.lock).\n"
            f"//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and\n"
            f"//! dropping external derive macros only); every further edit is logged in\n"
            f"//! docs/ghost-log/timely/port-audit.md. Measure against the original with\n"
            f"//! scripts/port_diff_timely.sh.\n\n")

def strip_derives(line, counts):
    m = DERIVE.search(line)
    if not m:
        return line
    items = [x.strip() for x in m.group(1).split(",") if x.strip()]
    kept = [x for x in items if x not in DROP_DERIVES]
    if len(kept) == len(items):
        return line
    counts["external derive dropped"] = counts.get("external derive dropped", 0) + 1
    if kept:
        return line[:m.start()] + "#[derive(" + ", ".join(kept) + ")]" + line[m.end():]
    return line[:m.start()] + line[m.end():]

def seed(mod, force):
    src = os.path.join(ORIG, mod)
    dst = os.path.join(PORT, mod)
    if not os.path.exists(src):
        print(f"{mod}: original missing"); return
    if os.path.exists(dst) and not force:
        body = [l for l in open(dst) if not l.startswith("//!") and l.strip()]
        if body and not all(l.startswith("pub mod ") for l in body):
            print(f"{mod}: already has a body, skipped (use --force)"); return
    counts = {}
    out = []
    for line in open(src):
        if COLUMNAR_ATTR.match(line):
            counts["#[columnar] attribute dropped"] = counts.get("#[columnar] attribute dropped", 0) + 1
            continue
        new = strip_derives(line, counts)
        for rx, rep, tag in RULES:
            n = len(rx.findall(new))
            if n:
                new = rx.sub(rep, new)
                counts[tag] = counts.get(tag, 0) + n
        out.append(new)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(header(mod))
        f.writelines(out)
    total = sum(counts.values())
    detail = ", ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
    print(f"{mod}: {len(out)} lines, {total} rewrites ({detail})")

if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    force = "--force" in sys.argv
    for m in (args or MODULES):
        seed(m, force)
