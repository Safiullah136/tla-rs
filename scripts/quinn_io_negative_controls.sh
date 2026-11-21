#!/usr/bin/env bash
# Negative controls for quinn's I/O records (A24; src/protocol/ghost_log_io.rs, docs/ghost-log/quinn/coupling.md
# §9): each control weakens one place where a record is written or stated and verifies the one function that
# must then fail; the last checks the lint that keeps the records' writers few.
#   scripts/quinn_io_negative_controls.sh <verus>
# 1. The MAX_DATA wrapper writes its frame without recording it: `send_max_data` must fail (`sent_gains`).
# 2. A segment that consumes a frame does not put it in the receive record: `couple::glog_rec` must fail.
# 3. A receive handler says nothing was handed in: `logged_recv` states `recvd_same` for `recvd_gains`; the
#    handler for MAX_DATA must fail (its record gained the frame).
# 4. A frame writer says nothing was written: `logged_emits_io` states `sent_same` for `sent_gains`;
#    `write_control_frames` must fail.
# 5. A record extended outside the wrappers (in `reset_acked`): `scripts/io_boundary_lint.py` must report it.
set -uo pipefail
verus=$1
cd "$(dirname "$0")/.."
rc=0
S=src/ports/quinn/connection/streams/state.rs
C=src/ports/quinn/connection/streams/couple.rs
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
        # `--verify-function` may take more than one function (a name shared by several impls); name where it failed
        echo "rejected: $name ($want fails; $(echo "$out" | grep -E -A3 '^error' | grep -m1 -- '-->' | sed 's/^ *--> *//'))"
    else
        echo "ACCEPTED: $name"; echo "$out" | grep "verification results\|^error" | head; rc=1
    fi
}
control "the MAX_DATA wrapper records nothing" $S \
    "    requires live ==> sent_last(log, f) && f == (qt::Frame::MaxData { max: vi(max) as nat }),
    ensures buf@ == old(buf)@ + crate::ports::quinn::support_specs::var_enc(0x10) + crate::ports::quinn::support_specs::var_enc(vi(max)),
        sent@@ == (if live { old(sent)@@.push(f) } else { old(sent)@@ }), // [Q8-2] the frame joins the send record
        live ==> crate::protocol::ghost_log_io::sent_gains(old(sent)@@, sent@@, seq![f]), !live ==> crate::protocol::ghost_log_io::sent_same(old(sent)@@, sent@@), // [A24] the send wrapper's contract
{
    proof { if live { sent.borrow_mut().cross(seq![f]);" \
    "    requires live ==> sent_last(log, f) && f == (qt::Frame::MaxData { max: vi(max) as nat }),
    ensures buf@ == old(buf)@ + crate::ports::quinn::support_specs::var_enc(0x10) + crate::ports::quinn::support_specs::var_enc(vi(max)),
        sent@@ == (if live { old(sent)@@.push(f) } else { old(sent)@@ }), // [Q8-2] the frame joins the send record
        live ==> crate::protocol::ghost_log_io::sent_gains(old(sent)@@, sent@@, seq![f]), !live ==> crate::protocol::ghost_log_io::sent_same(old(sent)@@, sent@@), // [A24] the send wrapper's contract
{
    proof { if live { /* NEGATIVE CONTROL: not recorded */" \
    "send_max_data" ports::quinn::connection::streams::state
control "a consumed frame is not recorded" $C \
    "    recvd.cross(recv_seq(r)); // [A24]" \
    "    recvd.cross(Seq::empty()); // NEGATIVE CONTROL [A24]" \
    "glog_rec" ports::quinn::connection::streams::couple
control "a receive handler says nothing was handed in" $S \
    "        &&& crate::protocol::ghost_log_io::recvd_gains(o.grecvd@@, self.grecvd@@, seq![f]) // the frame handed in
    }

    /// [port, Q3] Premise D10" \
    "        &&& crate::protocol::ghost_log_io::recvd_same(o.grecvd@@, self.grecvd@@) // NEGATIVE CONTROL
    }

    /// [port, Q3] Premise D10" \
    "received_max_data" ports::quinn::connection::streams::state
control "a frame writer says nothing was written" $S \
    "            && crate::protocol::ghost_log_io::sent_gains(o.gsent@@, self.gsent@@, couple::wframes(ws)) && crate::protocol::ghost_log_io::recvd_same(o.grecvd@@, self.grecvd@@)" \
    "            && crate::protocol::ghost_log_io::sent_same(o.gsent@@, self.gsent@@) && crate::protocol::ghost_log_io::recvd_same(o.grecvd@@, self.grecvd@@) /* NEGATIVE CONTROL */" \
    "write_control_frames" ports::quinn::connection::streams::state
# 5: the lint
[ -z "$(git status --porcelain $S)" ] || { echo "$S has changes: commit them first" >&2; exit 2; }
mutate $S "    pub(crate) fn reset_acked(&mut self, id: StreamId)
        requires old(self).wf(),
        ensures self.wf(),
            // [Q3] no step: the spec keeps the reset part (its largest offset sent is its final size)
            old(self).coupled_live() ==> self.coupled_live() && self.gsame(old(self)),
    {" "    pub(crate) fn reset_acked(&mut self, id: StreamId)
        requires old(self).wf(),
        ensures self.wf(),
            // [Q3] no step: the spec keeps the reset part (its largest offset sent is its final size)
            old(self).coupled_live() ==> self.coupled_live() && self.gsame(old(self)),
    {
        proof { self.gsent.borrow_mut().cross(Seq::empty()); } // NEGATIVE CONTROL" || { echo "NOT APPLIED: lint"; rc=1; }
if python3 scripts/io_boundary_lint.py >/dev/null; then echo "ACCEPTED: a record extended outside the wrappers"; rc=1
else echo "rejected: a record extended outside the wrappers (io_boundary_lint.py reports reset_acked)"; fi
git checkout -q $S
exit $rc
