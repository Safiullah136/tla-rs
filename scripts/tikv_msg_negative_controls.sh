#!/usr/bin/env bash
# Negative controls for the TiKV message specification (docs/ghost-log/tikv/dist-spec.md 7): each mutation removes a
# premise or a clause, and verification of the module must then fail (1 errors). Runs them in parallel on copies of src/.
W=$(cd "$(dirname "$0")/.." && pwd)
VERUS=${VERUS:-$HOME/.local/verus-shim/verus-1018}
B=${TMPDIR:-/dev/shm}/tikv-msg-nc-$$
rm -rf $B; mkdir -p $B
run() { # name file python-mutation modules
  d=$B/$1; mkdir -p $d; cp -r $W/src $d/src
  python3 - "$d/src/$2" <<PY
import sys
p=sys.argv[1]; s=open(p).read()
$3
open(p,'w').write(s)
PY
  (cd $d && $VERUS --crate-type=dylib src/lib.rs $4 > $d/log 2>&1; grep -E "verification results" $d/log > $d/result || echo "NO RESULT" > $d/result) &
}
run nc1 ports/tikv/surface/msg_run.rs "a='        net_req(cfg, runs), net_rep(cfg, runs), client_ok(cfg, runs[cfg.n]),\n    ensures req_ok(cfg, runs),'; assert s.count(a)==1; s=s.replace(a,'        net_req(cfg, runs), client_ok(cfg, runs[cfg.n]),\n    ensures req_ok(cfg, runs),')" "--verify-module ports::tikv::surface::msg_run"
run nc2 protocol/TiKV/msgs.rs "a='e.initial_floor.dom().contains(t) && e.tickets.dom().contains(t) && e.tickets[t] == ts,'; assert s.count(a)==1; s=s.replace(a,'e.initial_floor.dom().contains(t),')" "--verify-module protocol::TiKV::msg_spec"
run nc3 protocol/TiKV/msg_spec.rs "a='            && (s.tickets[t] == ts || ts < s.lower[t]),'; assert s.count(a)==1; s=s.replace(a,'            && s.tickets[t] == ts,')" "--verify-module protocol::TiKV::msg_spec"
run nc4 ports/tikv/surface/msg_run.rs "a='        &&& (cmd is Commit || cmd is Prewrite ==> exists|e1: int| #[trigger] sendable(cfg, r, y, e1, cmd))\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::surface::msg_run"
# [M6b] the log's certificate no longer holds a label to its opener: the Recv theorem must fail
run nc5 protocol/TiKV/ghost_log.rs "a='            Some(CEntry::Recv(_, m)) => req_of(label) == Some(m),\n            _ => req_of(label) is None,'; assert s.count(a)==1; s=s.replace(a,'            _ => true,')" "--verify-module ports::tikv::surface::msg_run"
# [M6b] a segment opens with a Tick whatever its label: the segment lemma must fail
run nc6 protocol/TiKV/ghost_log.rs "a='        Some(m) => Entry::Recv(cfg.n, m),'; assert s.count(a)==1; s=s.replace(a,'        Some(m) => Entry::Tick,')" "--verify-module protocol::TiKV::ghost_log"
wait
for n in nc1 nc2 nc3 nc4 nc5 nc6; do echo "$n: $(cat $B/$n/result)"; done
rm -rf $B
