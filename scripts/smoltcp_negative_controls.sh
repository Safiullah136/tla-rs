#!/usr/bin/env bash
# Negative controls for the smoltcp port's coupling (src/ports/smoltcp/socket/tcp.rs; docs/ghost-log/smoltcp/coupling.md
# §12, §13): each control weakens or breaks one definition the proofs read, and checks that the verifier (or, for the
# last one, the no-way-past lint) rejects it where it is used.
#   scripts/smoltcp_negative_controls.sh <verus> [word]  # from a checkout whose socket/tcp.rs has no local changes;
#                                                        # with a word, only the controls whose name contains it
# A function is named for `--verify-function` so that it matches one function only (the match is by substring:
# `listen` also matches `listen_endpoint`, so it is `Socket::listen`).
# StateMatch (coupling.md §12.6; first run 2026-11-20, logs in ~/gate-logs/smoltcp-statematch-nc-5a38aa0f):
# 1. `view`'s one code-read field reads LISTEN as open (`open_of`): `listen` cannot establish StateMatch.
# 2. `tie_una`'s modulo-2^32 clause reads the wrong ghost constant (`irs` for `iss`): `connect` cannot set it up.
# 3. `tie_out` is `true`: the send side no longer knows the transmit buffer's content (`lemma_max_sent_bound`).
# 4. `tie_incarnation`, the one `true` tie, made `incarnation == 0`: `listen` starts an incarnation, so the code
#    cannot keep it.
# The I/O boundary (coupling.md §13, A24):
# 5. `emit_recorded` does not cross the send record: its contract (`sent_gains` on `Ok`) must fail.
# 6. `process_io` says the send record is unchanged (`sent_same` for `sent_gains`): `process` crosses its reply, so
#    `lemma_process_cross`, which gives `process_io` at each return, must fail.
# 7. `process_io` says the receive record is unchanged (`recvd_same` for `recvd_gains`): the same lemma must fail.
# 8. A crossing outside the listed wrappers (in `listen`): it verifies (nothing is crossed), so only
#    `scripts/io_boundary_lint.py` stands in the way, and it must report it.
set -uo pipefail
verus=$1
only=${2:-}
cd "$(dirname "$0")/.."
f=src/ports/smoltcp/socket/tcp.rs
mod=ports::smoltcp::socket::tcp
rc=0
apply() {   # name, text to replace, replacement
    python3 - "$f" "$2" "$3" <<'PY' || { echo "NOT APPLIED: $1"; return 1; }
import sys
p, old, new = sys.argv[1:4]
s = open(p).read()
assert s.count(old) == 1, (old, s.count(old))
open(p, 'w').write(s.replace(old, new))
PY
}
control() {   # name, text to replace, replacement, function expected to fail
    name=$1; want=$4
    [ -z "$only" ] || [[ "$name" == *"$only"* ]] || return 0
    [ -z "$(git status --porcelain "$f")" ] || { echo "$f has changes: commit them first" >&2; exit 2; }
    apply "$name" "$2" "$3" || { rc=1; return; }
    # only the named function is verified, so an error is an error in it
    out=$(timeout 1500 "$verus" --crate-type=dylib src/lib.rs --triggers-mode silent --verify-only-module "$mod" --verify-function "$want" 2>&1); st=$?
    git checkout -q "$f"
    if [ $st -eq 124 ]; then
        echo "NO VERDICT (timeout): $name"; rc=1
    elif echo "$out" | grep -q "more than one match found"; then
        echo "NO VERDICT (the function name matches more than one function): $name"; rc=1
    elif echo "$out" | grep -q "verification results:: 0 verified, 1 errors"; then
        echo "rejected: $name ($want fails)"
    else
        echo "ACCEPTED: $name"; echo "$out" | grep "verification results\|^error" | head; rc=1
    fi
}
control "LISTEN read as open" \
    '    if s == State::Closed { Open::Closed } else if s == State::Listen { Open::Listen } else { Open::Active }' \
    '    if s == State::Closed { Open::Closed } else { Open::Active }' \
    Socket::listen
control "tie_una through irs" \
    '                &&& self.local_seq_no.0 == wrapm(self.gh.iss@ + e.una)' \
    '                &&& self.local_seq_no.0 == wrapm(self.gh.irs@ + e.una)' \
    connect
control "tie_out true" \
    '    pub closed spec fn tie_out(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> e.out == Seq::<u8>::empty()
        &&& open_of(self.state) == Open::Active ==> {
                &&& self.tx_buffer.spec_content() =~= unacked(e)
                &&& e.una == 0 ==> e.out.len() == 0
            }
    }' \
    '    pub closed spec fn tie_out(&self, e: Endpoint) -> bool {
        true
    }' \
    lemma_max_sent_bound
control "tie_incarnation kept by the code" \
    '    pub closed spec fn tie_incarnation(&self, e: Endpoint) -> bool {
        true
    }' \
    '    pub closed spec fn tie_incarnation(&self, e: Endpoint) -> bool {
        e.incarnation == 0
    }' \
    Socket::listen
control "emit_recorded does not cross" \
    '            if x is Ok { sent.cross(seq![TcpIo { wire: wire_of(pkt.0, pkt.1), seg: s.out_seg_w(wire_of(pkt.0, pkt.1)) }]); } // [A24]' \
    '            // (control 5: the crossing removed)' \
    emit_recorded
control "process: sent_same for sent_gains" \
    '        &&& sent_gains(o.sent_io(), self.sent_io(), self.reply_io(r))' \
    '        &&& sent_same(o.sent_io(), self.sent_io())' \
    lemma_process_cross
control "process: recvd_same for recvd_gains" \
    '        &&& recvd_gains(o.recvd_io(), self.recvd_io(), o.seg_io(ip_repr, repr))' \
    '        &&& recvd_same(o.recvd_io(), self.recvd_io())' \
    lemma_process_cross
# 8: the lint, not the verifier
name="a crossing outside the wrappers"
if [ -n "$only" ] && [[ "$name" != *"$only"* ]]; then exit $rc; fi
[ -z "$(git status --porcelain "$f")" ] || { echo "$f has changes: commit them first" >&2; exit 2; }
if apply "$name" '        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_app_none(l0); }
        let local_endpoint = local_endpoint.into();' '        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_app_none(l0); }
        proof { self.gh.sent.borrow_mut().cross(Seq::<TcpIo>::empty()); } // control 8
        let local_endpoint = local_endpoint.into();'; then
    out=$(python3 scripts/io_boundary_lint.py 2>&1); st=$?
    git checkout -q "$f"
    if [ $st -ne 0 ] && echo "$out" | grep -q "extended in \`listen\`, which is not a listed wrapper"; then
        echo "rejected: $name (io_boundary_lint reports it)"
    else
        echo "ACCEPTED: $name"; echo "$out" | tail -3; rc=1
    fi
else
    rc=1
fi
exit $rc
