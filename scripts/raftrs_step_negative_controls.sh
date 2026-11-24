#!/usr/bin/env bash
# Negative controls for raft-rs's IOMatch at a step against the log (theory/contract-framework.md §8.6;
# src/ports/raftrs/surface/bindings.rs, docs/ghost-log/raftrs/coupling.md): each control weakens one place and
# checks that what must then fail does.
#   scripts/raftrs_step_negative_controls.sh <verus>
# A mutation must leave the file well formed: a syntax error is reported as ACCEPTED, since no verification result
# is printed.
# 1. The step's send half is claimed without the invariant's `sent_ok` (the record against the log):
#    `lemma_sent_step` must fail.
# 2. The step's receive half is claimed without the core's `recvs_of` (the new `Recv` records read the message
#    handed in): `lemma_recv_step` must fail.
# 3. A message handed in reads as any `Recv` (`rx_reads` drops `recv_reads`): nothing fails, the statement is only
#    weaker; so the control is the converse, `rx_reads` asking more than `recvs_of` gives (the message is a local
#    one): `lemma_recv_step` must fail.
# 4. `ready` hands messages out and `step` is handed one, neither stating it against the log:
#    `scripts/locality/step_contracts.py --check` must report both (`missing-log`).
set -uo pipefail
verus=$1
cd "$(dirname "$0")/.."
rc=0
B=src/ports/raftrs/surface/bindings.rs
R=src/ports/raftrs/raw_node.rs
mutate() {   # file, text to replace (once), replacement
    python3 - "$1" "$2" "$3" <<'PY'
import sys
p, old, new = sys.argv[1:4]
s = open(p).read()
assert s.count(old) == 1, (old[:80], s.count(old))
open(p, 'w').write(s.replace(old, new))
PY
}
control() {   # name, file, text to replace, replacement, function expected to fail, its module
    name=$1; f=$2; old=$3; new=$4; want=$5; mod=$6
    [ -z "$(git status --porcelain "$f")" ] || { echo "$f has changes: commit them first" >&2; exit 2; }
    mutate "$f" "$old" "$new" || { echo "NOT APPLIED: $name"; rc=1; return; }
    out=$(timeout 2400 "$verus" --crate-type=dylib src/lib.rs --triggers-mode silent --verify-only-module "$mod" --verify-function "$want" 2>&1); st=$?
    git checkout -q "$f"
    if [ $st -eq 124 ]; then
        echo "NO VERDICT (timeout): $name"; rc=1
    elif echo "$out" | grep -qE "verification results:: [0-9]+ verified, [1-9][0-9]* errors"; then
        echo "rejected: $name ($want fails; $(echo "$out" | grep -E -A3 '^error' | grep -m1 -- '-->' | sed 's/^ *--> *//'))"
    else
        echo "ACCEPTED: $name"; echo "$out" | grep "verification results\|^error" | head; rc=1
    fi
}
control "the step's send half without the invariant's record against the log" $B \
    "    requires sent_ok(s1, voters, l), crate::protocol::ghost_log_exec::grows(s0, s1)," \
    "    requires crate::protocol::ghost_log_exec::grows(s0, s1), // NEGATIVE CONTROL: no sent_ok" \
    "lemma_sent_step" ports::raftrs::surface::bindings
control "the step's receive half without the core's recvs_of" $B \
    "    requires crate::protocol::ghost_log_io::recvd_gains(r0, r1, seq![m]), recvs_of(voters, l0, l1, m)," \
    "    requires crate::protocol::ghost_log_io::recvd_gains(r0, r1, seq![m]), l0.len() <= l1.len(), // NEGATIVE CONTROL: no recvs_of" \
    "lemma_recv_step" ports::raftrs::surface::bindings
control "the receive reading asks more than the core states" $B \
    "    |e: GEntry, m: Option<Message>| e is Recv && (m matches Some(x) ==> recv_modeled(x) && recv_reads(voters, e, x))" \
    "    |e: GEntry, m: Option<Message>| e is Recv && (m matches Some(x) ==> recv_modeled(x) && recv_reads(voters, e, x) && x.msg_type == MessageType::MsgHup) // NEGATIVE CONTROL" \
    "lemma_recv_step" ports::raftrs::surface::bindings
# 4: the step check
[ -z "$(git status --porcelain $R)" ] || { echo "$R has changes: commit them first" >&2; exit 2; }
python3 - $R <<'PY'
import sys, re
p = sys.argv[1]
s = open(p).read()
n = 0
for sig, pred in (('pub fn ready(&mut self)', 'sent_step'), ('pub fn step(&mut self, m: Message)', 'recv_step')):
    i = s.index('    ' + sig)
    j = s.index('crate::ports::raftrs::surface::bindings::' + pred + '(', i)
    k = s.index('\n', j)
    assert j - i < 4000
    s = s[:j] + '/* NEGATIVE CONTROL: no ' + pred + ' */' + s[k:]
    n += 1
assert n == 2
open(p, 'w').write(s)
PY
if [ -z "$(git status --porcelain $R)" ]; then
    echo "NOT APPLIED: step check"; rc=1
else
    d=$(mktemp -d "${TMPDIR:-/tmp}/raftrs-vir.XXXXXX")
    "$verus" --crate-type=dylib src/lib.rs --no-verify --log vir --log vir-option=no_type --log-dir "$d/vir" --triggers-mode silent >/dev/null 2>&1
    python3 scripts/locality/parse_vir.py "$d/vir/crate.vir" "$d/funcs.json" >/dev/null
    if python3 scripts/locality/step_contracts.py "$d/funcs.json" raft-rs --check > "$d/steps.md"; then
        echo "ACCEPTED: steps with no statement against the log"; rc=1
    elif grep -q "raft-rs send .*ready" "$d/steps.md" && grep -q "raft-rs recv .*step" "$d/steps.md"; then
        echo "rejected: steps with no statement against the log (step_contracts.py reports ready and step)"
    else echo "NO VERDICT: step check"; cat "$d/steps.md" | tail -8; rc=1; fi
    rm -rf "$d"
fi
git checkout -q $R
exit $rc
