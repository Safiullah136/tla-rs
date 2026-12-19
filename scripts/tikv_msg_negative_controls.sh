#!/usr/bin/env bash
# Negative controls for the TiKV message specification (docs/ghost-log/tikv/dist-spec.md 7): each mutation removes a
# premise or a clause, and verification of the module must then fail (1 errors). Runs them in parallel on copies of src/.
#   scripts/tikv_msg_negative_controls.sh [CONTROL ...]     (no argument: all of them)
W=$(cd "$(dirname "$0")/.." && pwd)
VERUS=${VERUS:-$HOME/.local/verus-shim/verus-1018}
B=${TMPDIR:-/dev/shm}/tikv-msg-nc-$$
rm -rf $B; mkdir -p $B
WANT=" $* "; RAN=""
run() { # name file python-mutation modules
  if [ "$WANT" != "  " ] && [ "${WANT#* $1 }" = "$WANT" ]; then return; fi
  RAN="$RAN $1"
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
run nc3 protocol/TiKV/msg_locks.rs "a='    &&& ((s.tickets.dom().contains(t) && s.tickets[t] == ts) || ts < s.lower[t]\n'; assert s.count(a)==1; s=s.replace(a,'    &&& ((s.tickets.dom().contains(t) && s.tickets[t] == ts)\n')" "--verify-module protocol::TiKV::msg_locks"
run nc4 ports/tikv/surface/msg_run.rs "a='        &&& (cmd is Commit || cmd is Prewrite ==> exists|e1: int| #[trigger] sendable(cfg, r, y, e1, cmd))\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::surface::msg_run"
# [M6b] the log's certificate no longer holds a label to its opener: the Recv theorem must fail
run nc5 protocol/TiKV/ghost_log.rs "a='            Some(CEntry::Recv(_, m)) => req_of(label) == Some(m),\n            _ => req_of(label) is None,'; assert s.count(a)==1; s=s.replace(a,'            _ => true,')" "--verify-module ports::tikv::surface::msg_run"
# [M6b] a segment opens with a Tick whatever its label: the segment lemma must fail
run nc6 protocol/TiKV/ghost_log.rs "a='        Some(m) => Entry::Recv(cfg.n, m),'; assert s.count(a)==1; s=s.replace(a,'        Some(m) => Entry::Tick,')" "--verify-module protocol::TiKV::ghost_log"
# [M5] the client is issued a commit timestamp without every key's prewrite acknowledged
run m5-partial protocol/TiKV/msg_locks.rs "a='    &&& forall|k: int| #[trigger] c[t].keys.contains(k) ==> reps.contains(Rep::Prewritten { txn: t, key: k }) || acked_le(reps, t, k, ts) || acked_at_lt(reps, t, k, ts)\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_locks"
# [M5] a client asks for a second commit timestamp while its first may be the ticket
run m5-twice protocol/TiKV/msg_locks.rs "a='    &&& forall|ts0: int| !#[trigger] issued.contains((t, ts0))\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_locks"
# [M5] an issued commit timestamp said to be the ticket whatever became of the transaction (a resolver aborted it)
run m5-aborted protocol/TiKV/msg_locks.rs "a='        || s.aborted.contains(t) || s.commits.dom().contains(t) || t <= s.safe_point)'; assert s.count(a)==1; s=s.replace(a,'        || s.commits.dom().contains(t) || t <= s.safe_point)')" "--verify-module protocol::TiKV::msg_locks"
# [M5] the acknowledged locks said to stand whatever fence an unacknowledged key carries
run m5-fence protocol/TiKV/msg_locks.rs "a='    exists|k: int| #[trigger] s.fence.contains((t, k)) && !acked(reps, t, k)\n}'; assert s.count(a)==1; s=s.replace(a,'    exists|k: int| #[trigger] s.fence.contains((t, k))\n}')" "--verify-module protocol::TiKV::msg_locks"
# [M5] an escape the primary store cannot refute on its own state (the client's cancellation)
run m5-escape protocol/TiKV/msg_locks.rs "a='        || s.aborted.contains(t) || s.commits.dom().contains(t) || t <= s.safe_point)'; assert s.count(a)==1; s=s.replace(a,'        || s.aborted.contains(t) || s.commits.dom().contains(t) || t <= s.safe_point || s.cancelled.contains(t))')" "--verify-module protocol::TiKV::msg_spec"
# [M5-b] the client cancels a transaction it requested an async prewrite for
run m5b-async protocol/TiKV/msg_spec.rs "a='    &&& !async_req(ms.reqs, t)\n}'; assert s.count(a)==1; s=s.replace(a,'}')" "--verify-module protocol::TiKV::msg_spec"
# [M5-b] the client cancels a transaction it was issued a commit timestamp for
run m5b-issued protocol/TiKV/msg_spec.rs "a='    &&& forall|ts0: int| !#[trigger] ms.issued.contains((t, ts0))\n    &&& !async_req(ms.reqs, t)'; assert s.count(a)==1; s=s.replace(a,'    &&& !async_req(ms.reqs, t)')" "--verify-module protocol::TiKV::msg_spec"
# [M5-b] a store prewrites a key as an async commit with no request for it
run m5b-origin protocol/TiKV/msg_spec.rs "a='            &&& ms.reqs.contains(m)\n            &&& serves(cfg, m, a)'; assert s.count(a)==1; s=s.replace(a,'            &&& serves(cfg, m, a)')" "--verify-module protocol::TiKV::msg_spec"
# [M3] the client decides without every key's async prewrite acknowledged
run m3-partial protocol/TiKV/msg_locks.rs "a='    &&& forall|k: int| #[trigger] c[t].keys.contains(k) ==> acked_le(reps, t, k, ts)\n    &&& exists'; assert s.count(a)==1; s=s.replace(a,'    &&& exists')" "--verify-module protocol::TiKV::msg_locks"
# [M3] the decided timestamp is above the acknowledged minima but is none of them
run m3-max protocol/TiKV/msg_locks.rs "a='    &&& exists|k: int| #[trigger] c[t].keys.contains(k) && reps.contains(Rep::PrewrittenAsync { txn: t, key: k, min: ts })\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_locks"
# [M3] the environment cancels a transaction whose client asked for an async prewrite
run m3-cancel protocol/TiKV/msg_spec.rs "a='            &&& (a matches Action::Cancel { txn } ==> !async_req(ms.reqs, txn))\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_spec"
# [M3] the primary store does not check the decision against its lock
run m3-floor protocol/TiKV/msg_spec.rs "a='            &&& handle_local(cfg, node_at(ms.ds, i), a) // [M3]\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_spec"
# [M3] the decision is sent by a client that asked for no async prewrite (it may have cancelled)
run m3-origin protocol/TiKV/msg_spec.rs "a='    &&& async_req(ms.reqs, t)\n    &&& decide_ready'; assert s.count(a)==1; s=s.replace(a,'    &&& decide_ready')" "--verify-module protocol::TiKV::msg_spec"
# [M3-b] a commit timestamp issued after a fallback without covering an acknowledged minimum
run m3b-mins protocol/TiKV/msg_locks.rs "a='reps.contains(Rep::Prewritten { txn: t, key: k }) || acked_le(reps, t, k, ts) || acked_at_lt'; assert s.count(a)==1; s=s.replace(a,'reps.contains(Rep::Prewritten { txn: t, key: k }) || acked_le(reps, t, k, ts + 1) || acked_at_lt')" "--verify-module protocol::TiKV::msg_locks"
# [M3-b] a commit timestamp issued for a transaction whose keys were all async-prewritten (no fallback)
run m3b-allasync protocol/TiKV/msg_locks.rs "a='    &&& exists|k: int| #[trigger] c[t].keys.contains(k) && acked_classic(reps, t, k)\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_locks"
# [M3-b] the fence's reply claimed to stand whatever the safe point collected
run m3b-fence-sp protocol/TiKV/msg_locks.rs "a='    s.lower.dom().contains(t) && !s.commits.dom().contains(t) && (fenced(c, s, t) || t <= s.safe_point)'; assert s.count(a)==1; s=s.replace(a,'    s.lower.dom().contains(t) && !s.commits.dom().contains(t) && fenced(c, s, t)')" "--verify-module protocol::TiKV::msg_locks"
# [M3-b] the primary's rollback under a fence requested without the fence's reply
run m3b-fence-origin protocol/TiKV/msgs.rs "a='        Req::RollbackFenced { txn: t } => has(Rep::Fenced { txn: t }),'; assert s.count(a)==1; s=s.replace(a,'        Req::RollbackFenced { txn: t } => e.initial_floor.dom().contains(t),')" "--verify-module protocol::TiKV::msg_spec"
# [M3-c] a secondary rolled back below the safe point on a fence's reply that does not say the transaction is uncommitted
run m3c-commit protocol/TiKV/msg_locks.rs "a='    s.lower.dom().contains(t) && !s.commits.dom().contains(t) && (fenced(c, s, t) || t <= s.safe_point)'; assert s.count(a)==1; s=s.replace(a,'    s.lower.dom().contains(t) && (fenced(c, s, t) || t <= s.safe_point)')" "--verify-module protocol::TiKV::msg_spec"
# [M3-d] a prewrite claims a decision against its transaction with no rollback record at the store
run m3d-record protocol/TiKV/msg_spec.rs "a='        Action::Prewrite { txn: t, key: k } => ev.decided_against ==> s.rollback.contains((t, k)),'; assert s.count(a)==1; s=s.replace(a,'        Action::Prewrite { txn: t, key: k } => true,')" "--verify-module protocol::TiKV::msg_spec"
# [M3-d] an async prewrite claims the fallback with no classic lock of the transaction at the store
run m3d-fallback protocol/TiKV/msg_spec.rs "a='            &&& (ev.fallen_back ==> exists|k2: int| #[trigger] s.locks.dom().contains(k2) && s.locks[k2] == t\n                && !s.mins.dom().contains(k2) && !s.pess.dom().contains(k2) && cfg.c[t].keys.contains(k2))'; assert s.count(a)==1; s=s.replace(a,'            &&& true')" "--verify-module protocol::TiKV::msg_spec"
# [M3-e] the primary's rollback on the fallback requested without a classic acknowledgement
run m3e-ack protocol/TiKV/msg_spec.rs "a='    &&& exists|k: int| #[trigger] acked_classic(ms.reps, t, k)\n}'; assert s.count(a)==1; s=s.replace(a,'}')" "--verify-module protocol::TiKV::msg_spec"
# [M3-e] the primary store rolls back on the fallback a transaction it has aborted already
run m3e-aborted protocol/TiKV/msg_spec.rs "a='        Action::AbortPrimary { txn: t } => ev.not_all_mins ==> !s.aborted.contains(t),'; assert s.count(a)==1; s=s.replace(a,'        Action::AbortPrimary { txn: t } => true,')" "--verify-module protocol::TiKV::msg_spec"
# [M3-f] a commit timestamp issued without clearing an acknowledged conflict point
run m3f-cp protocol/TiKV/msg_locks.rs "a='|| acked_at_lt(reps, t, k, ts)\n    &&& exists'; assert s.count(a)==1; s=s.replace(a,'|| acked_at(reps, t, k)\n    &&& exists')" "--verify-module protocol::TiKV::msg_locks"
# [M3-f] a store prewrites a pessimistic lock on its own, with no request
run m3f-local protocol/TiKV/msg_spec.rs "a='            &&& !(a is PrewritePessimistic) && !(a is PrewritePessimisticAsync) // [M3-f] a prewrite is on a request\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_spec"
# [M4] a GC request with a safe point the environment has not reached
run m4-sp protocol/TiKV/msgs.rs "a='        Req::Gc { sp } => e.safe_point >= sp,'; assert s.count(a)==1; s=s.replace(a,'        Req::Gc { sp } => true,')" "--verify-module protocol::TiKV::msg_spec"
# [M4] a Delete collected under an old reading of the safe point, the model asking for the current one
run m4-stale protocol/TiKV/model.rs "a='&& u != t ==> s.commits[u] > s.commits[t]),'; assert s.count(a)==1; s=s.replace(a,'&& u != t ==> s.commits[u] > s.safe_point),')" "--verify-module protocol::TiKV::compose"
# [M6c] a commit told by the primary not known to be in a reply: the commit request of a secondary cannot be sent
run m6c-told protocol/TiKV/msg_logs.rs "a='    &&& forall|t: int| #[trigger] abs(cfg, ms.ds).commit_auth.dom().contains(t) ==>\n        ms.reps.contains(Rep::Committed { txn: t, ts: abs(cfg, ms.ds).commit_auth[t] })\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_logs"
# [W1] a store's segment whose request nobody sent before its stamp
run w1-rx protocol/TiKV/msg_stamp.rs "a='    &&& forall|i: int, e: int| 0 <= i < cfg.n && 0 <= e < nsegs(logs, i) && req_of(lab(logs, i, e)) is Some ==>\n        #[trigger] seg_sent(logs, stamp, sends, i, e)\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_stamp"
# [W1] an async prewrite requested for a transaction the client cancels
run w1-cancel protocol/TiKV/msg_stamp.rs "a='begun_by(cfg, logs, stamp, tau, t) && never_cancelled(cfg, logs, t),'; assert s.count(a)==1; s=s.replace(a,'begun_by(cfg, logs, stamp, tau, t),')" "--verify-module protocol::TiKV::msg_stamp"
# [W1] a decision sent without every key's async prewrite acknowledged before it
run w1-told protocol/TiKV/msg_stamp.rs "a='            &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> told_le(cfg, logs, stamp, tau, t, k, ts)\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_stamp"
# [W1] the clients' promise on the safe point dropped
run w1-sp protocol/TiKV/msg_stamp.rs "a='    &&& sp_admitted(cfg, logs, sched)\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_stamp"
# [W1] the store's own check before it acts on a request dropped
run w1-local protocol/TiKV/msg_stamp.rs "a='    &&& req_of(l) is Some ==> handle_local(cfg, pre(logs, i, e), l.action, l.ev)\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module protocol::TiKV::msg_stamp"
# [W1] a reply the client relies on sent by a segment stamped after the send
run w1-late protocol/TiKV/msg_stamp.rs "a='    exists|j: int, e: int| #[trigger] produces(cfg, logs, j, e, r) && stamp[j][e] < tau\n'; assert s.count(a)==1; s=s.replace(a,'    exists|j: int, e: int| #[trigger] produces(cfg, logs, j, e, r)\n')" "--verify-module protocol::TiKV::msg_stamp"
# [W2] the command handed in after the call that recorded the segment
run w2-early ports/tikv/surface/wide_run.rs "a='    &&& handed_in(ri, x, u) && x < call_of(ri, first_pos::<TikvP>(final_log(ri), k)) && ri.recvd[x + 1][u] is Req\n'; assert s.count(a)==1; s=s.replace(a,'    &&& handed_in(ri, x, u) && ri.recvd[x + 1][u] is Req\n')" "--verify-module ports::tikv::surface::wide_run"
# [W2] the network hands a store a command the client handed out later
run w2-net ports/tikv/surface/wide_run.rs "a='re.sent[y + 1][w] == ri.recvd[x + 1][u] && re.ts[y] < ri.ts[x]\n    &&& exists'; assert s.count(a)==1; s=s.replace(a,'re.sent[y + 1][w] == ri.recvd[x + 1][u]\n    &&& exists')" "--verify-module ports::tikv::surface::wide_run"
# [W2] the client hands a command out without being able to send the request a store answers
run w2-client ports/tikv/surface/wide_run.rs "a='    &&& exists|e1: int| #[trigger] may_send(cfg, runs, y, e1, m)\n}'; assert s.count(a)==1; s=s.replace(a,'}')" "--verify-module ports::tikv::surface::wide_run"
# [W2] a store hands out a reply no segment of its log tells
run w2-tx ports/tikv/surface/wide_run.rs "a='    &&& forall|j: int| 0 <= j < cfg.n ==> tx_wide(#[trigger] runs[j])\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::surface::wide_run"
# [W2] the client cancels a transaction it asked an async prewrite for
run w2-cancel ports/tikv/surface/wide_run.rs "a='    &&& (m matches Req::PrewriteAsync { txn, .. } ==> never_cancelled(cfg, finals(runs), txn))\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::surface::wide_run"
# [W2] a reply the client holds was handed to it in a later call
run w2-got ports/tikv/surface/wide_run.rs "a='    handed_in(r, y1, u) && y1 < y && r.recvd[y1 + 1][u] is Rep'; assert s.count(a)==1; s=s.replace(a,'    handed_in(r, y1, u) && r.recvd[y1 + 1][u] is Rep')" "--verify-module ports::tikv::surface::wide_run"
# [W3] a commit command no longer asks for its keys' commits: the cover lemma must fail
run w3-cmd ports/tikv/surface/asks.rs "a='    ||| (m matches Req::CommitKey { txn, ts, .. } && txn == t && ts == cts)\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::surface::asks"
# [W3] a segment appended whatever its label: the record no longer holds per request
run w3-push ports/tikv/surface/asks.rs "a='    requires segs_ask(cfg, l0, l, cmd), label_asked(cfg, label, cmd),\n    ensures #[trigger] segs_ask(cfg, l0, action_seg(cfg, l, label), cmd),'; assert s.count(a)==1; s=s.replace(a,'    requires segs_ask(cfg, l0, l, cmd),\n    ensures #[trigger] segs_ask(cfg, l0, action_seg(cfg, l, label), cmd),')" "--verify-module ports::tikv::surface::asks"
# [W3] the concurrent host's effect step takes segments its command does not ask for: the run's invariant must fail
run w3-effect ports/tikv/storage/txn/sched_ghost.rs "a='        crate::ports::tikv::surface::asks::segs_ask(old(st_half)@.cfg, old(st_half)@.log, st1.log, old(tok).value()->Taken_0.spec_cmd()), // [DS-W3] per request\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::storage::txn::sched_ghost"
# [W3] the concurrent run's step record without the per-request clause: the run's receive record must fail
run w3-recv ports/tikv/storage/txn/sched_store.rs "a='        &&& crate::ports::tikv::surface::asks::segs_ask(cfg, log.take(b0.log as int), log.take(b1.log as int), ins[b1.served->Some_0 as int])\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::storage::txn::sched_store"
# [W3] the sequential host's call contract without the per-request clause: the run's receive record must fail
run w3-call ports/tikv/storage/txn/scheduler.rs "a='\n            && crate::ports::tikv::surface::asks::segs_ask(h0.e.cfg(), h0.e.log(), h1.e.log(), cmd))'; assert s.count(a)==1; s=s.replace(a,')')" "--verify-only-module ports::tikv::storage::txn::scheduler --verify-function lemma_seg_who"
# [W4] the log's certificate without the store's own check: the run theorem's core must fail
run w4-cert protocol/TiKV/ghost_log.rs "a='        local_cert(c.0, c.1, s, s_, label) && own_ok(c.0, c.1, s, label) // [DS-W4]'; assert s.count(a)==1; s=s.replace(a,'        local_cert(c.0, c.1, s, s_, label)')" "--verify-module protocol::TiKV::msg_stamp"
# [W4] a collapse or a pessimistic rollback with evidence: a segment with no request must carry none
run w4-noreq protocol/TiKV/ghost_log.rs "a='        Action::Collapse { .. } | Action::PessimisticRollback { .. } => label.ev == no_ev(),\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-only-module protocol::TiKV::ghost_log --verify-function lemma_own_ok"
# [W4] an async prewrite of a pessimistic lock claims a fallback with no classic lock of the transaction at the store
run w4-witness ports/tikv/surface/pess_async.rs "a='        fb ==> pa_fb_held(cfg, replay(l), start_ts.0 as int), // [DS-W4] the fallback\'s witness, the store\'s own\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-only-module ports::tikv::surface::pess_async --verify-function lemma_pa_async_rec"
# [W4] an async decision recorded whatever the primary lock's minimum
run w4-decide ports/tikv/surface/onepc.rs "a='        replay(log).lock_min.dom().contains(cfg.c[t].primary) && replay(log).lock_min[cfg.c[t].primary] <= ts,\n    ensures\n        log_inv(cfg, i, action_seg(cfg, log, decide_label(t, ts))), fully_closed'; assert s.count(a)==1; s=s.replace(a,'    ensures\n        log_inv(cfg, i, action_seg(cfg, log, decide_label(t, ts))), fully_closed')" "--verify-only-module ports::tikv::surface::onepc --verify-function lemma_onepc_decide"
# [W5] a step's reply record lists every reply as told, whatever its segments tell
run w5-told ports/tikv/surface/store.rs "a='    ISet::new(|p: crate::protocol::TiKV::msg_spec::Rep| exists|e: int|\n        crate::protocol::ghost_log_compose::nsegs::<crate::protocol::TiKV::ghost_log::TikvP>(h) <= e && #[trigger] seg_tells(log, e, p))'; assert s.count(a)==1; s=s.replace(a,'    ISet::new(|p: crate::protocol::TiKV::msg_spec::Rep| true)')" "--verify-only-module ports::tikv::surface::store --verify-function lemma_told_since_matched"
# [W5] a told record kept across later steps with no argument that its segments stay where they closed
run w5-ext ports/tikv/surface/store.rs "a='                lemma_seg_tells_extends(log, log2, e, p);\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-only-module ports::tikv::surface::store --verify-function lemma_reply_matched_extends"
# [W5] the concurrent host hands out a told record it did not match against the history
run w5-host ports/tikv/storage/txn/scheduler.rs "a='                        crate::ports::tikv::surface::store::lemma_told_since_matched(h, e.log());\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::storage::txn::scheduler"
# [W6] the status segment recorded for a transaction that never began
run w6-begun ports/tikv/surface/replies.rs "a='        tx_known(cfg, t), primary_home(cfg, t) == si, begun(env, t),\n    ensures ({\n        let log2 = action_seg(cfg, log1, observe_label(t));\n        &&& store_inv(cfg, si, log2, v1) && store_composed(cfg, si, log2, env, others, sch1.push(0)) && onepc_prims_ok(cfg, replay(log2))\n        &&& extends(log1, log2)\n        &&& forall|u: int| #[trigger] replay(log1).abort_auth'; assert s.count(a)==1; s=s.replace(a,a.replace(', begun(env, t),',','))" "--verify-only-module ports::tikv::surface::replies --verify-function lemma_status_observe"
# [W6] a status segment said to tell a rollback though the store holds the commit authority for the transaction
run w6-aborted ports/tikv/surface/replies.rs "a='        replay(log2).abort_auth.contains(t) && !replay(log2).commit_auth.dom().contains(t)\n'; assert s.count(a)==1; s=s.replace(a,'        replay(log2).abort_auth.contains(t)\n')" "--verify-only-module ports::tikv::surface::replies --verify-function lemma_status_tells_aborted"
# [W6] the hosts record the status segment of a status check with no certificate for it
run w6-host ports/tikv/storage/txn/scheduler.rs "a='                                    crate::ports::tikv::surface::replies::lemma_status_observe(cfg, si, log1, env0, oth, sch1, v1, t);\n'; assert s.count(a)==2; s=s.replace(a,'')" "--verify-module ports::tikv::storage::txn::scheduler"
# [W7] a commit command that does not ask for the decision it carries: the decision's segment is not served by it
run w7-ask ports/tikv/surface/asks.rs "a='    ||| m == (Req::Decide { txn: t, ts: cts })\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-module ports::tikv::storage::txn::scheduler"
# [W7] a crossed request admitted with no readiness at the store
run w7-admit ports/tikv/storage/txn/sched_ghost.rs "a='        super::sched_store::fine_stable(st_half@.cfg, st_half@.id, st_half@.log, st_half@.env, st_half@.others, srv.value().1),\n    ensures arr.id() == inv.constant().arr_id, arr.value() == srv.value().1,'; assert s.count(a)==1; s=s.replace(a,'    ensures arr.id() == inv.constant().arr_id, arr.value() == srv.value().1,')" "--verify-only-module ports::tikv::storage::txn::sched_ghost --verify-function ghost_store_admit"
# [W7] the crossing's ticket names another place of the receive record
run w7-cross ports/tikv/storage/txn/sched_ghost.rs "a='        let tracked t = g.srv.insert(a, (ins0.len(), cmd));'; assert s.count(a)==1; s=s.replace(a,'        let tracked t = g.srv.insert(a, (ins0.len() + 1, cmd));')" "--verify-only-module ports::tikv::storage::txn::sched_ghost --verify-function ghost_store_cross"
# [W8] a reply said to tell what it says with no record of it in the log
run w8-match ports/tikv/surface/wide_run.rs "a='    requires o.rep is Some ==> crate::ports::tikv::surface::store::reply_matched(log, o.rep->Some_0), out_says(o, p),'; assert s.count(a)==1; s=s.replace(a,'    requires out_says(o, p),')" "--verify-only-module ports::tikv::surface::wide_run --verify-function lemma_matched_tells"
# [W8] the client's per-request premise dropped
run w8-client ports/tikv/surface/wide_run.rs "a='        rx_req(cfg, runs[i]), net_req(cfg, runs), client_backs(cfg, runs),'; assert s.count(a)==1; s=s.replace(a,'        rx_req(cfg, runs[i]), net_req(cfg, runs),')" "--verify-only-module ports::tikv::surface::wide_run --verify-function lemma_backed_req"
# [W8] a sequential host's run that does not start from a fresh store
run w8-fresh ports/tikv/storage/txn/scheduler.rs "a='        host_run(hs), host_fresh(hs[0]),\n        ts.len() + 1 == hs.len(), te.len() == ts.len(), gx::timing_ok(host_trun(hs, ts, te)),\n    ensures\n        rm::run_shape(host_trun(hs, ts, te)),\n        gx::final_log(host_trun(hs, ts, te)) == hs[hs.len() - 1].e.log(),\n        crate::ports::tikv::surface::wide_run::rx_req(hs[0].e.cfg(), host_trun(hs, ts, te)),\n        crate::ports::tikv::surface::wide_run::tx_wide'; assert s.count(a)==1; s=s.replace(a,a.replace('host_run(hs), host_fresh(hs[0]),','host_run(hs),'))" "--verify-only-module ports::tikv::storage::txn::scheduler --verify-function theorem_host_run_wide"
# [W9] a store decides on its own state at a timestamp that is not the largest minimum of its locks
run w9-own-decide protocol/TiKV/msg_spec.rs "a='            &&& exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && s.mins[k] == ts\n        },\n        Req::CommitKey'; assert s.count(a)==1; s=s.replace(a,'        },\n        Req::CommitKey')" "--verify-only-module protocol::TiKV::msg_spec --verify-function lemma_own_send"
# [W9] a store commits a key on its own state at a timestamp other than its commit authority's
run w9-own-commit protocol/TiKV/msg_spec.rs "a='        Req::CommitKey { txn: t, ts, .. } => s.commit_auth.dom().contains(t) && s.commit_auth[t] == ts,\n        _ => false,'; assert s.count(a)==1; s=s.replace(a,'        Req::CommitKey { txn: t, ts, .. } => s.commit_auth.dom().contains(t),\n        _ => false,')" "--verify-only-module protocol::TiKV::msg_spec --verify-function lemma_own_send"
# [W9] a segment whose request nobody sent runs with no send by the store itself
run w9-send protocol/TiKV/msg_stamp.rs "a='                theorem_msg_step(cfg, mid, mid2, MsgLabel::Send(m));\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-only-module protocol::TiKV::msg_stamp --verify-function lemma_msg_entry"
# [W9] a segment's request neither sent by a client nor one the store's own state lets it send
run w9-seg protocol/TiKV/msg_stamp.rs "a='        #[trigger] seg_sent(logs, stamp, sends, i, e) || seg_own(cfg, logs, i, e)\n'; assert s.count(a)==1; s=s.replace(a,'        #[trigger] seg_sent(logs, stamp, sends, i, e) || true\n')" "--verify-only-module protocol::TiKV::msg_stamp --verify-function lemma_msg_entry"
# [W9] a read answered with no premise that its snapshot was issued
run w9-reads ports/tikv/surface/wide_run.rs "a='        net_req(cfg, runs), net_rep(cfg, runs), client_backs(cfg, runs), client_reads(cfg, runs),'; assert s.count(a)==1; s=s.replace(a,'        net_req(cfg, runs), net_rep(cfg, runs), client_backs(cfg, runs),')" "--verify-only-module ports::tikv::surface::wide_run --verify-function theorem_exec_tikv_records"
# [W9] a read's snapshot issued at any time, before the read's segment or after
run w9-snap ports/tikv/surface/wide_run.rs "a='    &&& 0 <= e < nsegs(logs, cfg.n) && stamp[cfg.n][e] < stamp[i][k]\n'; assert s.count(a)==1; s=s.replace(a,'    &&& 0 <= e < nsegs(logs, cfg.n)\n')" "--verify-only-module ports::tikv::surface::wide_run --verify-function lemma_send_early"
# [W9] the concurrent run's step record without the clause for an update that names no command: the receive record must fail
run w9-recv ports/tikv/storage/txn/sched_store.rs "a='    &&& (b1.served is None ==> crate::ports::tikv::surface::asks::segs_read(log.take(b0.log as int), log.take(b1.log as int)))\n'; assert s.count(a)==1; s=s.replace(a,'')" "--verify-only-module ports::tikv::storage::txn::sched_store --verify-function lemma_chost_seg_asked"
# [W9] the concurrent host records, for no command, segments that are not a read's
run w9-host ports/tikv/storage/txn/sched_ghost.rs "a='        crate::ports::tikv::surface::asks::segs_read(old(st_half)@.log, st1.log),\n    ensures st_half.id() == old(st_half).id(), st_half@ == st1,'; assert s.count(a)==1; s=s.replace(a,'    ensures st_half.id() == old(st_half).id(), st_half@ == st1,')" "--verify-only-module ports::tikv::storage::txn::sched_ghost --verify-function ghost_store_decide"
wait
for n in $RAN; do echo "$n: $(cat $B/$n/result)"; done
rm -rf $B
