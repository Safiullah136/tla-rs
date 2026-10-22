//! [T2-3d] The readiness of a gated command of any kind, and what one command's effect leaves of another's
//! readiness: the host's steps (`storage/txn/scheduler.rs`, `Host`) keep every live command ready across every
//! other live command's effect. A command's readiness reads the history through its keys' freshness facts at its
//! own timestamps (`fresh_at` at its commit timestamp, `fresh_start` at its start timestamp) and the evidence
//! fields; an effect writes freshness only at its own timestamps (`eff_ex_at`, `eff_ex_start`: the segment lemmas'
//! frame clauses, `segments.rs` / `abort.rs`); the spec's well-formedness at the run's state (`run_wf`: the tickets
//! injective and never a begun transaction's timestamp) keeps the two apart when the commands act for distinct
//! transactions (`txns_disjoint`). Prewrites are not admitted yet (their readiness is the transaction's status).

use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, Proj, replay};
use crate::ports::tikv::surface::codec::kid;
use crate::ports::tikv::surface::views::MvccView;
use crate::ports::tikv::surface::couple::{fresh_at, fresh_start};
use crate::ports::tikv::surface::abort::{rl_excluded_at, rl_excluded_start, rl_fresh, rl_key, rl_txn, rl_cts, resolve_keys_cost};
use crate::ports::tikv::surface::compose_bridge::{run_wf, begun, ticketed, authorized, resolve_evidence, resolve_evidence_at, abort_evidence_keys, lemma_resolve_evidence_frame};
use crate::ports::tikv::surface::drivers::{commit_ready, commit_evidence, cleanup_ready, abort_evidence, rollback_ready, check_ready_log, check_view_ok, lite_ready, resolve_ready};
use crate::ports::tikv::storage::txn::commands::Command;

verus! {

// ---------------------------------------------------------------------------------------------------
// [T2-3d] Readiness of a gated command of any kind, and what one command's effect leaves of another's
// ---------------------------------------------------------------------------------------------------

/// The log-dependent readiness of a gated command: the kind's premises and evidence (a check's byte-counter clause
/// on the lock is `cmd_view_ok`, read at its snapshot). Prewrites are not admitted here (a prewrite's readiness is
/// the transaction's status at the store, to be framed per transaction: a follow-up), nor the kinds outside the gate.
pub open spec fn cmd_ready(cfg: TCfg, log: Seq<Entry>, env: Seq<Entry>, cmd: Command) -> bool {
    match cmd {
        Command::Commit(c) => commit_ready(cfg, 0, log, c) && commit_evidence(cfg, log, env, c),
        Command::Cleanup(c) => cleanup_ready(cfg, 0, log, c) && abort_evidence(cfg, log, env, c),
        Command::Rollback(c) => rollback_ready(cfg, 0, log, c) && abort_evidence_keys(cfg, log, env, c.keys@, c.start_ts.0 as int),
        Command::CheckTxnStatus(c) => check_ready_log(cfg, 0, log, env, c),
        Command::ResolveLockLite(c) => lite_ready(cfg, 0, log, env, c),
        // a resolve within the write-size bound (`MAX_TXN_WRITE_SIZE`): it resolves every lock and chains no read phase
        Command::ResolveLock(c) => resolve_ready(cfg, 0, log, env, c) && c.scan_key is None
            && resolve_keys_cost(c.key_locks@, c.txn_status@, c.key_locks@.len() as int) < crate::ports::tikv::storage::mvcc::MAX_TXN_WRITE_SIZE as int,
        _ => false,
    }
}

/// The keys a command's latch lock covers (`gen_lock`: `Lock::new` over them).
pub open spec fn cmd_keys(cmd: Command) -> Seq<crate::ports::tikv::txn_types::Key> {
    match cmd {
        Command::Commit(c) => c.keys@,
        Command::Cleanup(c) => seq![c.key],
        Command::Rollback(c) => c.keys@,
        Command::CheckTxnStatus(c) => seq![c.primary_key],
        Command::ResolveLockLite(c) => c.resolve_keys@,
        Command::ResolveLock(c) => Seq::new(c.key_locks@.len(), |j: int| c.key_locks@[j].0),
        _ => Seq::empty(),
    }
}

/// The view-dependent premise of a gated command (read at its snapshot).
pub open spec fn cmd_view_ok(cmd: Command, v: MvccView) -> bool {
    match cmd { Command::CheckTxnStatus(c) => check_view_ok(c, v), _ => true }
}

/// The transactions a command acts for.
pub open spec fn cmd_has_txn(cmd: Command, t: int) -> bool {
    match cmd {
        Command::Commit(c) => t == c.lock_ts.0 as int,
        Command::Cleanup(c) => t == c.start_ts.0 as int,
        Command::Rollback(c) => t == c.start_ts.0 as int,
        Command::CheckTxnStatus(c) => t == c.lock_ts.0 as int,
        Command::ResolveLockLite(c) => t == c.start_ts.0 as int,
        Command::ResolveLock(c) => exists|j: int| 0 <= j < c.key_locks@.len() && (#[trigger] rl_txn(c.key_locks@, j)).0 as int == t,
        _ => false,
    }
}
/// Two commands acting for no common transaction (what keeps one's effect out of the other's readiness).
pub open spec fn txns_disjoint(a: Command, b: Command) -> bool {
    forall|t: int| !((#[trigger] cmd_has_txn(a, t)) && cmd_has_txn(b, t))
}

/// The timestamps an effect of `cmd` writes: the commit timestamps it installs and the transactions it rolls back
/// (`eff_ex_at`: what a `fresh_at` fact must avoid), the commit timestamps it installs (`eff_ex_start`: what a
/// `fresh_start` fact must avoid). An empty request writes nothing.
pub open spec fn eff_ex_at(cmd: Command, x: int) -> bool {
    match cmd {
        Command::Commit(c) => x == c.commit_ts.0 as int,
        Command::Cleanup(c) => x == c.start_ts.0 as int,
        Command::Rollback(c) => c.keys@.len() > 0 && x == c.start_ts.0 as int,
        Command::CheckTxnStatus(c) => x == c.lock_ts.0 as int,
        Command::ResolveLockLite(c) => c.resolve_keys@.len() > 0 && (if c.commit_ts.0 != 0 { x == c.commit_ts.0 as int } else { x == c.start_ts.0 as int }),
        Command::ResolveLock(c) => rl_excluded_at(c.key_locks@, c.txn_status@, c.key_locks@.len() as int, x),
        _ => false,
    }
}
pub open spec fn eff_ex_start(cmd: Command, x: int) -> bool {
    match cmd {
        Command::Commit(c) => x == c.commit_ts.0 as int,
        Command::ResolveLockLite(c) => c.resolve_keys@.len() > 0 && c.commit_ts.0 != 0 && x == c.commit_ts.0 as int,
        Command::ResolveLock(c) => rl_excluded_start(c.key_locks@, c.txn_status@, c.key_locks@.len() as int, x),
        _ => false,
    }
}

/// What an effect of `e` leaves of the log facts a readiness reads: every key's freshness at the timestamps it did
/// not write, and the evidence fields (the segment lemmas' frame clauses, `segments.rs` / `abort.rs`).
pub open spec fn log_frame(s0: Proj, s1: Proj, e: Command) -> bool {
    &&& forall|k2: int, c2: int| !eff_ex_at(e, c2) && #[trigger] fresh_at(s0, k2, c2) ==> fresh_at(s1, k2, c2)
    &&& forall|k2: int, t2: int| !eff_ex_start(e, t2) && #[trigger] fresh_start(s0, k2, t2) ==> fresh_start(s1, k2, t2)
    &&& s1.commit_auth == s0.commit_auth
    &&& s1.abort_auth == s0.abort_auth
}

/// A decided-against transaction began: the evidence of a rollback at a key (`abort_evidence_keys`' clause).
proof fn lemma_abort_key_begun(cfg: TCfg, log: Seq<Entry>, env: Seq<Entry>, k: int, t: int)
    requires
        run_wf(log, env),
        k == cfg.c[t].primary ==> begun(env, t),
        k != cfg.c[t].primary ==> replay(log).abort_auth.contains(t) || replay(env).cancelled.contains(t),
    ensures begun(env, t),
{
}

/// A begun transaction's ticket (`cts`) is not what `e` writes as a timestamp of another transaction: not a commit
/// timestamp `e` installs (the tickets are injective, and `e` acts for other transactions) and not a transaction `e`
/// rolls back (a ticket is never a begun transaction's timestamp, and `e`'s transactions began).
pub proof fn lemma_not_excluded_at(cfg: TCfg, log: Seq<Entry>, env: Seq<Entry>, e: Command, t: int, cts: int)
    requires run_wf(log, env), cmd_ready(cfg, log, env, e), !cmd_has_txn(e, t), ticketed(env, t, cts),
    ensures !eff_ex_at(e, cts),
{
    let ev = replay(env);
    if eff_ex_at(e, cts) {
        match e {
            Command::Commit(c) => {
                let te = c.lock_ts.0 as int;
                assert(ticketed(env, te, c.commit_ts.0 as int));
                assert(te == t);
            },
            Command::Cleanup(c) => {
                let te = c.start_ts.0 as int;
                lemma_abort_key_begun(cfg, log, env, kid(c.key.0@), te);
                assert(ev.tickets[t] != te);
            },
            Command::Rollback(c) => {
                let te = c.start_ts.0 as int;
                lemma_abort_key_begun(cfg, log, env, kid(c.keys@[0].0@), te);
                assert(ev.tickets[t] != te);
            },
            Command::CheckTxnStatus(c) => {
                let te = c.lock_ts.0 as int;
                assert(ev.tickets[t] != te);
            },
            Command::ResolveLockLite(c) => {
                let te = c.start_ts.0 as int;
                if c.commit_ts.0 != 0 {
                    assert(ticketed(env, te, c.commit_ts.0 as int));
                    assert(te == t);
                } else {
                    lemma_abort_key_begun(cfg, log, env, kid(c.resolve_keys@[0].0@), te);
                    assert(ev.tickets[t] != te);
                }
            },
            Command::ResolveLock(c) => {
                let kl = c.key_locks@;
                let st = c.txn_status@;
                let j = choose|j: int| 0 <= j < kl.len() && ((#[trigger] rl_cts(st, kl, j)).0 != 0 && rl_cts(st, kl, j).0 as int == cts
                    || rl_cts(st, kl, j).0 == 0 && rl_txn(kl, j).0 as int == cts);
                let tj = rl_txn(kl, j).0 as int;
                assert(rl_key(kl, j) == kl[j].0.0@);
                assert(resolve_evidence_at(cfg, log, env, kl, st, j));
                if rl_cts(st, kl, j).0 != 0 {
                    assert(ticketed(env, tj, rl_cts(st, kl, j).0 as int));
                    assert(tj == t);
                    assert(cmd_has_txn(e, t));
                } else {
                    lemma_abort_key_begun(cfg, log, env, kid(rl_key(kl, j)), tj);
                    assert(ev.tickets[t] != tj);
                }
            },
            _ => {},
        }
    }
}

/// A begun transaction's timestamp is not a commit timestamp `e` installs.
pub proof fn lemma_not_excluded_start(cfg: TCfg, log: Seq<Entry>, env: Seq<Entry>, e: Command, t: int)
    requires run_wf(log, env), cmd_ready(cfg, log, env, e), begun(env, t),
    ensures !eff_ex_start(e, t),
{
    let ev = replay(env);
    if eff_ex_start(e, t) {
        match e {
            Command::Commit(c) => { assert(ticketed(env, c.lock_ts.0 as int, c.commit_ts.0 as int)); },
            Command::ResolveLockLite(c) => { assert(ticketed(env, c.start_ts.0 as int, c.commit_ts.0 as int)); },
            Command::ResolveLock(c) => {
                let kl = c.key_locks@;
                let st = c.txn_status@;
                let j = choose|j: int| 0 <= j < kl.len() && (#[trigger] rl_cts(st, kl, j)).0 != 0 && rl_cts(st, kl, j).0 as int == t;
                assert(rl_key(kl, j) == kl[j].0.0@);
                assert(resolve_evidence_at(cfg, log, env, kl, st, j));
                assert(ticketed(env, rl_txn(kl, j).0 as int, rl_cts(st, kl, j).0 as int));
            },
            _ => {},
        }
    }
}

/// The readiness of a live command `x` survives the effect of another live command `e` acting for other
/// transactions: its freshness facts are at its own timestamps, which `e` does not write; its evidence fields are
/// untouched.
pub proof fn lemma_ready_kept(cfg: TCfg, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, x: Command, e: Command)
    requires
        run_wf(log0, env), cmd_ready(cfg, log0, env, x), cmd_ready(cfg, log0, env, e), txns_disjoint(x, e),
        log_frame(replay(log0), replay(log1), e),
    ensures cmd_ready(cfg, log1, env, x),
{
    let s0 = replay(log0);
    let s1 = replay(log1);
    match x {
        Command::Commit(c) => {
            let t = c.lock_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            assert(cmd_has_txn(x, t));
            lemma_not_excluded_at(cfg, log0, env, e, t, cts);
            assert forall|j: int| 0 <= j < c.keys@.len() implies fresh_at(s1, kid((#[trigger] c.keys@[j]).0@), cts) by {
                assert(fresh_at(s0, kid(c.keys@[j].0@), cts));
            }
            assert(commit_ready(cfg, 0, log1, c));
            assert(commit_evidence(cfg, log1, env, c));
        },
        Command::Cleanup(c) => {
            let t = c.start_ts.0 as int;
            lemma_abort_key_begun(cfg, log0, env, kid(c.key.0@), t);
            lemma_not_excluded_start(cfg, log0, env, e, t);
            assert(fresh_start(s1, kid(c.key.0@), t));
            assert(cleanup_ready(cfg, 0, log1, c));
            assert(abort_evidence(cfg, log1, env, c));
        },
        Command::Rollback(c) => {
            let t = c.start_ts.0 as int;
            assert forall|j: int| 0 <= j < c.keys@.len() implies fresh_start(s1, kid((#[trigger] c.keys@[j]).0@), t) by {
                lemma_abort_key_begun(cfg, log0, env, kid(c.keys@[j].0@), t);
                lemma_not_excluded_start(cfg, log0, env, e, t);
                assert(fresh_start(s0, kid(c.keys@[j].0@), t));
            }
            assert(rollback_ready(cfg, 0, log1, c));
            assert forall|j: int| 0 <= j < c.keys@.len() implies ({
                let k = kid((#[trigger] c.keys@[j]).0@);
                &&& (k == cfg.c[t].primary ==> begun(env, t))
                &&& (k != cfg.c[t].primary ==> replay(log1).abort_auth.contains(t) || replay(env).cancelled.contains(t))
            }) by {}
            assert(abort_evidence_keys(cfg, log1, env, c.keys@, t));
        },
        Command::CheckTxnStatus(c) => {
            let t = c.lock_ts.0 as int;
            lemma_not_excluded_start(cfg, log0, env, e, t);
            assert(fresh_start(s1, kid(c.primary_key.0@), t));
            assert(check_ready_log(cfg, 0, log1, env, c));
        },
        Command::ResolveLockLite(c) => {
            let t = c.start_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            assert(cmd_has_txn(x, t));
            if c.commit_ts.0 != 0 {
                lemma_not_excluded_at(cfg, log0, env, e, t, cts);
                assert forall|j: int| 0 <= j < c.resolve_keys@.len() implies fresh_at(s1, kid((#[trigger] c.resolve_keys@[j]).0@), cts) by {
                    assert(fresh_at(s0, kid(c.resolve_keys@[j].0@), cts));
                }
            } else {
                assert forall|j: int| 0 <= j < c.resolve_keys@.len() implies fresh_start(s1, kid((#[trigger] c.resolve_keys@[j]).0@), t) by {
                    lemma_abort_key_begun(cfg, log0, env, kid(c.resolve_keys@[j].0@), t);
                    lemma_not_excluded_start(cfg, log0, env, e, t);
                    assert(fresh_start(s0, kid(c.resolve_keys@[j].0@), t));
                }
                assert forall|j: int| 0 <= j < c.resolve_keys@.len() implies ({
                    let k = kid((#[trigger] c.resolve_keys@[j]).0@);
                    &&& (k == cfg.c[t].primary ==> begun(env, t))
                    &&& (k != cfg.c[t].primary ==> replay(log1).abort_auth.contains(t) || replay(env).cancelled.contains(t))
                }) by {}
                assert(abort_evidence_keys(cfg, log1, env, c.resolve_keys@, t));
            }
            assert(lite_ready(cfg, 0, log1, env, c));
        },
        Command::ResolveLock(c) => {
            let kl = c.key_locks@;
            let st = c.txn_status@;
            assert forall|j: int| 0 <= j < kl.len() implies ({
                let k = kid(#[trigger] rl_key(kl, j));
                if rl_cts(st, kl, j).0 != 0 { fresh_at(s1, k, rl_cts(st, kl, j).0 as int) }
                else { fresh_start(s1, k, rl_txn(kl, j).0 as int) }
            }) by {
                let k = kid(rl_key(kl, j));
                let tj = rl_txn(kl, j).0 as int;
                assert(cmd_has_txn(x, tj));
                assert(resolve_evidence_at(cfg, log0, env, kl, st, j));
                if rl_cts(st, kl, j).0 != 0 {
                    let cj = rl_cts(st, kl, j).0 as int;
                    assert(ticketed(env, tj, cj));
                    lemma_not_excluded_at(cfg, log0, env, e, tj, cj);
                    assert(fresh_at(s0, k, cj));
                } else {
                    lemma_abort_key_begun(cfg, log0, env, k, tj);
                    lemma_not_excluded_start(cfg, log0, env, e, tj);
                    assert(fresh_start(s0, k, tj));
                }
            }
            assert(rl_fresh(s1, kl, st, 0));
            lemma_resolve_evidence_frame(cfg, log0, log1, env, kl, st, kl.len() as int);
            assert(resolve_evidence(cfg, log1, env, kl, st, kl.len() as int));
            assert(resolve_ready(cfg, 0, log1, env, c));
        },
        _ => {},
    }
}

} // verus!
