#!/usr/bin/env python3
"""Require meaningful contract violations to fail Verus verification.

All runs use isolated copies. A failed parse/type check is not a successful
negative test. The ordinary example and all positive probe controls must
verify before any negative test is accepted.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


SOURCE = Path(__file__).resolve().parent
VERUS = os.environ.get("VERUS_BIN", "verus")
RESULT = re.compile(r"verification results:: (\d+) verified, (\d+) errors?")
SEMANTIC_FAILURE = re.compile(
    r"assertion failed|precondition not satisfied|postcondition not satisfied|"
    r"invariant not satisfied"
)

MUTATIONS = [
    (
        "snapshot loses the compacted sum",
        "image.rs",
        "        self.sum = result;",
        "        self.sum = 0;",
    ),
    (
        "crash erases the durable image",
        "implementation.rs",
        "        self.mode = Mode::Down;",
        "        self.mode = Mode::Down;\n        self.disk = Image::empty();",
    ),
    (
        "query sends the opposite result",
        "implementation.rs",
        "        let ok = limit >= length;",
        "        let ok = limit < length;",
    ),
]

# These probes have no requires clause: their premises are established from
# concrete initial histories, so an inconsistent precondition cannot hide a bug.
PROBE_IMPORTS = """use vstd::prelude::*;
use crate::framework::{self as f};
use crate::model::{self as m, Action, Event, Service};
use crate::rules::{PersistEvent, SendAckEvent};
"""

EXCHANGE_GOOD = PROBE_IMPORTS + """
verus! {
proof fn exchange_control() {
    let h = seq![Event::Persist(10), Event::Persist(20), Event::SendAck(1)];
    reveal_with_fuel(f::valid, 4);
    reveal_with_fuel(f::replay, 4);
    assert(f::valid::<Service>(m::init(), h));
    // Ack(1) may move before Persist(20): Persist(10) remains before it.
    f::typed_swap::<Service, PersistEvent, SendAckEvent>(
        m::init(), h, 1, PersistEvent(20), SendAckEvent(1));
}
}
"""

EXCHANGE_BAD = PROBE_IMPORTS + """
verus! {
proof fn illegal_exchange() {
    let h = seq![Event::Persist(10), Event::SendAck(1)];
    reveal_with_fuel(f::valid, 3);
    reveal_with_fuel(f::replay, 3);
    assert(f::valid::<Service>(m::init(), h));
    // This call must fail: Ack(1) cannot precede its own Persist(10).
    f::typed_swap::<Service, PersistEvent, SendAckEvent>(
        m::init(), h, 0, PersistEvent(10), SendAckEvent(1));
}
}
"""

CLOSE_GOOD = PROBE_IMPORTS + """
verus! {
proof fn close_control() {
    let h = seq![Event::Persist(10), Event::SendAck(1)];
    let path = seq![Action::Append(10)];
    reveal_with_fuel(f::boundaries, 3);
    reveal_with_fuel(f::valid, 3);
    reveal_with_fuel(f::replay, 3);
    reveal_with_fuel(f::spec_valid, 3);
    reveal_with_fuel(f::spec_run, 3);
    assert(f::valid::<Service>(m::init(), h));
    assert(f::log_inv::<Service>(m::init(), h));
    f::close_with_path::<Service>(m::init(), h, path);
    assert(f::log_inv::<Service>(m::init(), h.push(Event::Close)));
    assert(f::last_boundary::<Service>(h.push(Event::Close)) == h.len() + 1);
}
}
"""

CLOSE_BAD = CLOSE_GOOD.replace("fn close_control()", "fn illegal_close()").replace(
    "let path = seq![Action::Append(10)];", "let path = Seq::<Action>::empty();"
)

APPEND_GOOD = PROBE_IMPORTS + """
verus! {
proof fn ordinary_append_control() {
    let h = seq![Event::Persist(10)];
    let delta = seq![Event::Persist(20)];
    reveal_with_fuel(f::boundaries, 3);
    reveal_with_fuel(f::valid, 3);
    reveal_with_fuel(f::replay, 3);
    assert(f::valid::<Service>(m::init(), h + delta));
    assert(f::log_inv::<Service>(m::init(), h));
    // An ordinary effect extends the open tail without closing it.
    f::log_inv_append::<Service>(m::init(), h, delta);
}
}
"""

APPEND_BAD = APPEND_GOOD.replace(
    "fn ordinary_append_control()", "fn uncertified_marker()"
).replace(
    "let delta = seq![Event::Persist(20)];", "let delta = seq![Event::Close];"
).replace(
    "// An ordinary effect extends the open tail without closing it.",
    "// This call must fail: Close needs a certified action path, even though\n"
    "    // the marker is enabled and does not change the replay state."
)


def verify(directory, label, expected_errors=False):
    completed = subprocess.run(
        [VERUS, "--crate-type=lib", "--no-cheating", str(directory / "lib.rs")],
        cwd=directory,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=180,
    )
    output = completed.stdout
    result = RESULT.search(output)
    if expected_errors:
        passed = (
            completed.returncode != 0
            and result is not None
            and int(result[2]) > 0
            and SEMANTIC_FAILURE.search(output) is not None
        )
    else:
        passed = completed.returncode == 0 and result is not None and int(result[2]) == 0
    if not passed:
        expected = "semantic verification failure" if expected_errors else "successful verification"
        raise SystemExit(f"FAIL: {label}: expected {expected}\n{output}")
    if expected_errors:
        print(f"PASS: {label}: {result[2]} verification error(s), as expected", flush=True)
    else:
        print(f"PASS: {label}: {result[1]} verified, 0 errors", flush=True)


def copy_sources(target, source_directory=SOURCE):
    target.mkdir()
    for source in source_directory.glob("*.rs"):
        shutil.copy2(source, target / source.name)


def add_probe(target, content):
    (target / "contract_probe.rs").write_text(content)
    with (target / "lib.rs").open("a") as lib:
        lib.write("\npub mod contract_probe;\n")


def main():
    with tempfile.TemporaryDirectory(prefix="ghost-log-contract-negative-") as tmp:
        root = Path(tmp)
        baseline = root / "baseline"
        copy_sources(baseline)
        verify(baseline, "unmodified example")

        for index, (label, probe) in enumerate([
            ("legal exchange control", EXCHANGE_GOOD),
            ("legal closing path control", CLOSE_GOOD),
            ("ordinary open-tail append control", APPEND_GOOD),
        ]):
            target = root / f"control-{index}"
            copy_sources(target, baseline)
            add_probe(target, probe)
            verify(target, label)

        for index, (label, filename, old, new) in enumerate(MUTATIONS):
            target = root / f"mutation-{index}"
            copy_sources(target, baseline)
            path = target / filename
            content = path.read_text()
            if content.count(old) != 1:
                raise SystemExit(f"FAIL: {label}: mutation must match exactly once in {filename}")
            path.write_text(content.replace(old, new))
            verify(target, label, expected_errors=True)

        for index, (label, probe) in enumerate([
            ("Ack moved before its own Persist", EXCHANGE_BAD),
            ("Close claims a changed state is Tau", CLOSE_BAD),
            ("ordinary append bypasses Close certification", APPEND_BAD),
        ]):
            target = root / f"invalid-proof-{index}"
            copy_sources(target, baseline)
            add_probe(target, probe)
            verify(target, label, expected_errors=True)


if __name__ == "__main__":
    main()
