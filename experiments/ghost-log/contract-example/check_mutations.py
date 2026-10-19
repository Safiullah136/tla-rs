#!/usr/bin/env python3
"""Require meaningful contract violations to fail Verus verification.

All runs use isolated copies. A failed parse/type check is not a successful
negative test. The ordinary example and all positive probe controls must
verify before any negative test is accepted.
"""
import os
from concurrent.futures import ThreadPoolExecutor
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
        "row commit records a value different from the physical tuple",
        "table.rs",
        "new: *resource.cell.value(),",
        "new: 0,",
    ),
    (
        "tuple guard cannot authorize a different key",
        "table.rs",
        "self.write(key, Tracked(&mut guard), value);",
        "self.write(0, Tracked(&mut guard), value);",
    ),
    (
        "holding a row lock does not freeze the global history",
        "table.rs",
        "let ghost before = ledger.history@;",
        "let ghost before = ledger.history@; assert(before == g.history());",
    ),
    (
        "row unlock omits its log append",
        "table.rs",
        "ledger.history.advance(before + m::delta(response));",
        "ledger.history.advance(before);",
    ),
    (
        "exchange returns a value not certified by its history",
        "table.rs",
        "(old, receipt)",
        "(0, receipt)",
    ),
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


MUTATIONS += [
    (
        "query changes state without recording its effect",
        "concurrent.rs",
        "    let ok = value.server.reply(limit);",
        "    let ok = value.server.reply(limit);\n    proof { value.server.log@ = h; }",
    ),
    (
        "unlock exposes a corrupt shared representation",
        "concurrent.rs",
        "        value.server.persist_batch(batch);",
        "        value.server.persist_batch(batch);\n        value.server.ram.sum = 1;",
    ),
    (
        "writer acknowledges the wrong batch index",
        "concurrent.rs",
        "        value.server.ack(index);",
        "        value.server.ack(0);",
    ),
    (
        "batch persistence changes an entry value",
        "batch.rs",
        "            self.push(batch[i],Ghost(data + batch@.take(i as int)));",
        "            self.push(0,Ghost(data + batch@.take(i as int)));",
    ),
    (
        "sequential batch skips its last Ack",
        "examples.rs",
        "    while i < batch.len()\n        invariant\n            server.inv()",
        "    while i < batch.len() && i + 1 < batch.len()\n        invariant\n            server.inv()",
    ),
    (
        "sequential query observes the pre-batch state",
        "examples.rs",
        "    server.persist_batch(batch);\n    server.reply(limit);",
        "    server.reply(limit);\n    server.persist_batch(batch);",
    ),
    (
        "final delivery skips the actual receive operation",
        "concurrent.rs",
        "            let msg = value.server.deliver(i);received.push(msg);",
        "            let msg = value.server.sent[i];received.push(msg);",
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



INTERLEAVING_GOOD = PROBE_IMPORTS + """
use crate::concurrent_rules as cr;
verus! {
proof fn arbitrary_queries_control() {
    let h = seq![Event::Persist(10), Event::SendReply {limit:0,ok:false},
        Event::Persist(20), Event::SendAck(1), Event::SendReply {limit:1,ok:false},
        Event::SendReply {limit:2,ok:true}, Event::SendAck(2)];
    reveal_with_fuel(f::boundaries, 9);
    reveal_with_fuel(f::valid, 9);
    reveal_with_fuel(f::replay, 9);
    assert(f::valid::<Service>(m::init(),h));
    assert(f::log_inv::<Service>(m::init(),h));
    cr::close_complete(h);
}
}
"""

INTERLEAVING_BAD = INTERLEAVING_GOOD.replace(
    "fn arbitrary_queries_control()", "fn incomplete_interval()"
).replace("Event::SendReply {limit:2,ok:true}, Event::SendAck(2)",
          "Event::SendReply {limit:2,ok:true}")

# The composed contract must admit interference between sections while still
# preserving the exact events and contiguity of each individual section.
COMPOSITION_GOOD = PROBE_IMPORTS + """
use crate::concurrent_framework as cf;
use crate::concurrent_rules as cr;
use crate::batch::persist_events;
verus! {
#[verifier::rlimit(20)]
proof fn composed_history_control() {
    let before = Seq::<Event>::empty();
    let batch = seq![10u64, 20u64];
    let hp = seq![Event::Persist(10), Event::Persist(20)];
    let q1 = hp.push(Event::SendReply {limit:0,ok:false});
    let h1 = q1.push(Event::SendAck(1));
    let q2 = h1.push(Event::SendReply {limit:2,ok:true});
    let h2 = q2.push(Event::SendAck(2));
    reveal_with_fuel(persist_events,3);
    reveal_with_fuel(cr::append_steps,3);
    cf::interference_refl(before,cr::queries());
    assert(persist_events(batch) =~= seq![Event::Persist(10),Event::Persist(20)]);
    assert(before + persist_events(batch) =~= persist_events(batch));
    assert(cf::operation(before,hp,persist_events(batch),cr::queries()));
    cf::operations_one(before,hp,persist_events(batch),cr::queries());
    assert(q1.take(hp.len() as int) =~= hp);
    assert(cf::interference(hp,q1,cr::queries()));
    assert(h1 =~= q1 + seq![Event::SendAck(1)]);
    assert(cf::operation(hp,h1,seq![Event::SendAck(1)],cr::queries()));
    cf::operations_push(before,hp,h1,cr::append_steps(batch,0,0),
        seq![Event::SendAck(1)],cr::queries());
    assert(q2.take(h1.len() as int) =~= h1);
    assert(cf::interference(h1,q2,cr::queries()));
    assert(q2 + seq![Event::SendAck(2)] =~= q2.push(Event::SendAck(2)));
    assert(cf::operation(h1,h2,seq![Event::SendAck(2)],cr::queries()));
    cf::operations_push(before,h1,h2,cr::append_steps(batch,0,1),
        seq![Event::SendAck(2)],cr::queries());
    assert(cf::operations(before,h2,cr::append_steps(batch,0,2),cr::queries()));
    cr::append_effect(before,h2,batch);
    assert(f::replay::<Service>(m::init(),h2).entries == batch);
    assert(cr::complete(f::replay::<Service>(m::init(),h2)));
}
}
"""

COMPOSITION_SPLIT_BAD = COMPOSITION_GOOD.replace(
    "fn composed_history_control()", "fn query_splits_one_batch()"
).replace(
    "let hp = seq![Event::Persist(10), Event::Persist(20)];",
    "let hp = seq![Event::Persist(10), Event::SendReply {limit:0,ok:false}, Event::Persist(20)];"
)

COMPOSITION_MISSING_BAD = COMPOSITION_GOOD.replace(
    "fn composed_history_control()", "fn composed_history_omits_ack()"
).replace("let h2 = q2.push(Event::SendAck(2));", "let h2 = q2;")

# Injected inside concurrent.rs to exercise private access to the actual lock.
STALE_GOOD = """
#[verifier::rlimit(20)]
pub fn interference_control() {
    hide(f::log_inv); hide(f::valid); hide(f::replay);
    reveal(Session::history);
    let mut session = Session::new();
    let shared = session.share();
    proof { use_type_invariant(&session); }
    let ghost before = session.logical();
    let ghost last = session.history();
    query(&shared,1);
    let (value,guard) = shared.acquire_writer(Tracked(session.last.borrow()));
    proof {
        history_rules::query_interference(last,value.server.log@);
        assert(value.server.logical().entries == before.entries);
        assert(value.server.log@.take(value.server.log@.len() as int) =~= value.server.log@);
    }
    guard.release(&shared,value);
}
"""
STALE_BAD = STALE_GOOD.replace("fn interference_control()", "fn stale_shared_state()").replace(
    "assert(value.server.logical().entries == before.entries);",
    "assert(value.server.logical().sent == before.sent);"
)

HISTORY_IMPORTS = PROBE_IMPORTS + """
use crate::concurrent_lock::Shared;
use crate::concurrent_framework as cf;
use crate::concurrent_rules as cr;
"""
HISTORY_GOOD = HISTORY_IMPORTS + """
verus! {
#[verifier::rlimit(20)]
fn query_handoff_control() {
    hide(f::log_inv); hide(f::valid); hide(f::replay);
    let mut batch = Vec::new(); batch.push(10u64);
    let (shared,Tracked(last)) = Shared::new();
    let (mut value,guard) = shared.acquire_writer(Tracked(&last));
    let ghost h = value.server.log@;
    proof { cr::query_interference(Seq::empty(),h); }
    let _ok = value.server.reply(1);
    proof {
        assert(value.server.log@.take(h.len() as int) =~= h);
        assert(cf::interference(h,value.server.log@,cr::queries()));
        cf::interference_transitive(value.last@@,h,value.server.log@,cr::queries());
    }
    guard.release(&shared,value);
}
}
"""
HISTORY_BAD = HISTORY_GOOD.replace(
    "fn query_handoff_control()", "fn query_forges_writer_record()"
).replace("let _ok = value.server.reply(1);",
          "let _ok = value.server.reply(1); value.server.persist_batch(&batch);")

GROW_GOOD = """
#[verifier::rlimit(20)]
pub fn growth_control() {
    hide(f::log_inv); hide(f::valid); hide(f::replay);
    reveal(Session::history);
    use vstd::rwlock::RwLockPredicate;
    let mut batch = Vec::new(); batch.push(10u64);
    let mut session = Session::new();
    let ghost before = session.history();
    session.append(&batch);
    proof { history_rules::append_effect(before,session.history(),batch@); }
    let shared = session.share();
    proof {
        use_type_invariant(&session);
        assert(session.history().len() > 0) by {
            if session.history().len() == 0 { reveal_with_fuel(f::replay,1); assert(session.logical().entries.len() == 0); }
        }
    }
    let (mut value,guard) = shared.acquire_writer(Tracked(session.last.borrow()));
    proof {
        assert(guard.before().len() > 0);
        assert(value.server.log@.take(value.server.log@.len() as int) =~= value.server.log@);
    }
    // rollback probe insertion point
    guard.release(&shared,value);
}
"""
GROW_BAD = GROW_GOOD.replace("fn growth_control()", "fn history_rewinds()").replace(
    "// rollback probe insertion point", """
    value.server = crate::implementation::Server::new();
    proof {
        value.last.borrow_mut().update(session.last.borrow_mut(),value.server.log@);
        contracts::interference_refl(value.server.log@,history_rules::queries());
        assert(shared.pred().inv(value));
    }
    """
)


MULTI_PREFIX_GOOD = PROBE_IMPORTS + """
verus! {
proof fn prefix_receipt_control() {
    use crate::history_resource::HistoryAuth;
    use crate::concurrent_framework::extends;
    let h = seq![Event::Persist(10)];
    let next = h.push(Event::Persist(20));
    let tracked mut auth = HistoryAuth::new(h);
    let tracked first = auth.snapshot();
    let tracked second = first.duplicate();
    assert(next.take(h.len() as int) =~= h);
    auth.advance(next);
    auth.resume(&first);
    auth.resume(&second);
    assert(extends(first@,auth@));
    assert(extends(second@,auth@));
    assert(first@ != auth@);
}
}
"""
MULTI_STABLE_GOOD = PROBE_IMPORTS + """
verus! {
proof fn multiwriter_stability_control() {
    use crate::multiwriter_rules as mr;
    let h = seq![Event::Persist(10)];
    let next = h.push(Event::Persist(20));
    reveal_with_fuel(f::replay,3);
    assert(next.take(h.len() as int) =~= h);
    mr::stable(h,next);
    assert(mr::state(next).entries[0] == 10);
    assert(mr::state(next).entries.len() == 2);
    // The old entry remains valid; equality of the entire sequence does not.
}
}
"""
MULTI_STABLE_BAD = MULTI_STABLE_GOOD.replace(
    "// The old entry remains valid; equality of the entire sequence does not.",
    "assert(mr::state(h).entries == mr::state(next).entries);",
)
MULTI_RECHECK_GOOD = PROBE_IMPORTS + """
verus! {
#[verifier::rlimit(30)]
fn ack_recheck_control() {
    let (shared,Tracked(mut credits)) = crate::multiwriter_lock::Shared::new();
    let tracked one = credits.split(1);
    let mut client = crate::multiwriter::Client::new(shared);
    let mut data = Vec::new(); data.push(10u64);
    let batch = client.persist(&data,Tracked(one));
    client.ack_if_needed(Tracked(batch.persisted.borrow()),batch.end);
    let receipt = client.snapshot();
    proof { crate::multiwriter_rules::stable(batch.history(),receipt@@); }
    let sent = client.ack_if_needed(Tracked(receipt.borrow()),batch.end);
    assert(!sent);
}
}
"""
MUTATIONS += [
    ("multiwriter sends Ack without its current check", "multiwriter.rs",
     "if !found {", "if true {"),
    ("multiwriter skips its batch acknowledgements", "multiwriter.rs",
     "while i < batch.end", "while i < batch.start"),
    ("multiwriter records a different Ack than it sent", "multiwriter.rs",
     "if sent { seq![Event::SendAck(i)] } else { Seq::empty() }",
     "if sent { seq![Event::SendAck(0)] } else { Seq::empty() }"),
    ("history receipt incorrectly promises equality", "history_resource.rs",
     "ensures extends(p@, self@),", "ensures p@ == self@,"),
    ("join treats overlapping batches as complete coverage", "multiwriter_rules.rs",
     "indices(a,a+x.len()).disjoint(indices(b,b+y.len())),", "true,"),
]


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
            and "Resource limit" not in output
            and "rlimit" not in output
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

        controls = []
        for index, (label, probe) in enumerate([
            ("legal exchange control", EXCHANGE_GOOD),
            ("legal closing path control", CLOSE_GOOD),
            ("ordinary open-tail append control", APPEND_GOOD),
            ("arbitrary query interleaving control", INTERLEAVING_GOOD),
            ("composed log contract derives data and Ack effects", COMPOSITION_GOOD),
            ("query-only handoff control", HISTORY_GOOD),
            ("duplicated prefix receipts survive a new writer", MULTI_PREFIX_GOOD),
            ("existing entry survives another writer", MULTI_STABLE_GOOD),
            ("already acknowledged entry takes the checked skip branch", MULTI_RECHECK_GOOD),
        ]):
            target = root / f"control-{index}"
            copy_sources(target, baseline)
            add_probe(target, probe)
            controls.append((target,label))

        pending = []
        for index, (label, filename, old, new) in enumerate(MUTATIONS):
            target = root / f"mutation-{index}"
            copy_sources(target, baseline)
            path = target / filename
            content = path.read_text()
            # Match code independently of formatting. Preserve all surrounding
            # source so syntax/type errors cannot masquerade as proof failures.
            positions = [i for i, char in enumerate(content) if not char.isspace()]
            compact = "".join(content[i] for i in positions)
            needle = "".join(old.split())
            if compact.count(needle) != 1:
                raise SystemExit(f"FAIL: {label}: mutation must match exactly once in {filename}")
            start = compact.index(needle)
            left, right = positions[start], positions[start + len(needle) - 1] + 1
            path.write_text(content[:left] + new + content[right:])
            pending.append((target, label))

        for index, (label, probe) in enumerate([
            ("Ack moved before its own Persist", EXCHANGE_BAD),
            ("Close claims a changed state is Tau", CLOSE_BAD),
            ("ordinary append bypasses Close certification", APPEND_BAD),
            ("incomplete interleaving closes before Ack", INTERLEAVING_BAD),
            ("composed log contract rejects queries inside a batch", COMPOSITION_SPLIT_BAD),
            ("composed log contract rejects a missing Ack", COMPOSITION_MISSING_BAD),
            ("query appends a non-query effect at the lock boundary", HISTORY_BAD),
            ("multiwriter cannot retain whole-state equality", MULTI_STABLE_BAD),
        ]):
            target = root / f"invalid-proof-{index}"
            copy_sources(target, baseline)
            add_probe(target, probe)
            pending.append((target, label))

        for label, probe, bad in [
            ("stable entries follow from the fixed interference contract", STALE_GOOD, False),
            ("stale shared-state equality crosses unlock", STALE_BAD, True),
            ("log prefix is preserved at release", GROW_GOOD, False),
            ("release rejects rollback even when LockInv holds", GROW_BAD, True),
        ]:
            target = root / f"handoff-{len(controls)}-{len(pending)}"
            copy_sources(target, baseline)
            path = target / "concurrent.rs"
            content = path.read_text()
            pos = content.rfind("\n}")
            path.write_text(content[:pos] + "\n" + probe + content[pos:])
            if bad:
                pending.append((target,label))
            else:
                controls.append((target,label))

        # Independent temporary trees; keep solver concurrency bounded.
        with ThreadPoolExecutor(max_workers=2) as pool:
            good = [pool.submit(verify,target,label) for target,label in controls]
            for future in good:
                future.result()
            futures = [pool.submit(verify,target,label,True) for target,label in pending]
            for future in futures:
                future.result()


if __name__ == "__main__":
    main()
