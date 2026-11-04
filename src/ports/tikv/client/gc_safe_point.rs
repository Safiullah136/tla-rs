//! [C-1] The client side of the GC safe point: TiDB's min-start-ts report and the GC worker's safe-point
//! computation, client-go's commit path, and etcd's session lease — translated into spec functions (the Go
//! is `pkg/domain/infosync/info.go: ReportMinStartTS`, `pkg/store/gcworker/gc_worker.go: calcNewSafePoint`,
//! `calcSafePointByMinStartTS`, `calcGlobalMinStartTS`, `runGCJob`, `pkg/domain/schema_validator.go: Check`,
//! `txnkv/transaction/2pc.go: execute`; TiDB `release-8.5`, client-go `tidb-8.5`; the ledger of every departure
//! is docs/ghost-log/tikv/client-model.md §5). The theorems: P-GC1 (gc.md §4) follows from the report protocol
//! while the instance's session holds and the transaction is younger than `tidb_gc_max_wait_time`
//! (`theorem_report_protects`); and, the session lapsed with the instance alive, a client execution issues a
//! `Prewrite` the spec refuses — the committer's own later checks (the schema validator, the 24 h age limit)
//! not stopping it (`theorem_lapse_witness`). Nothing here is assumed about the lease beyond etcd's documented
//! semantics: an entry lives while its lease does, and a lease can expire while its holder is alive.
use vstd::prelude::*;
use crate::protocol::TiKV::model::*;

verus! {

// ---------------------------------------------------------------------------------------------------
// The state the client code reads and writes
// ---------------------------------------------------------------------------------------------------

/// One TiDB instance: the start timestamps of its current transactions (the process list's `CurTxnStartTS`;
/// DDL sessions skipped, cursors and internal sessions folded in — ledger L2), whether its InfoSyncer's etcd
/// session is held (the lease of its `/tidb/server/minstartts/<id>` entry), its info schema version and its
/// schema validator.
pub struct Instance {
    pub txns: Set<int>,
    pub session_held: bool,
    pub schema_ver: int,
    pub validator: Validator,
}

/// `schemaValidator`'s fields that `Check` reads.
pub struct Validator {
    pub started: bool,
    pub restart_ver: int,
    pub latest_ver: int,
    /// `latestSchemaExpire`, as a timestamp (ledger L1: physical time and TSO timestamps are one integer line)
    pub latest_expire: int,
}

/// The cluster's GC settings: `tidb_gc_life_time` (floored at 10 min by `validateGCLifeTime`),
/// `tidb_gc_max_wait_time` (default 24 h), the schema lease (default 45 s); all as timestamp offsets (L1).
pub struct ClientCfg {
    pub life_time: int,
    pub max_wait_time: int,
    pub schema_lease: int,
}

/// etcd's `/tidb/server/minstartts/<instance>` entries: present while the instance's session lease is.
pub type Etcd = Map<int, int>;

/// The GC worker's record: `tikv_gc_safe_point` as last computed (`loadTime(gcSafePointKey)`), the value saved
/// for the clients' caches (`saveSafePoint`, etcd `tikv.GcSavedSafePoint`), and the one uploaded to PD, which
/// TiKV's GC manager reads — the spec's `safe_point`.
pub struct GcWorker {
    pub last_safe_point: Option<int>,
    pub saved: int,
    pub uploaded: int,
}

pub enum CheckResult { Succ, Fail, Unknown }

// ---------------------------------------------------------------------------------------------------
// info.go: ReportMinStartTS, storeMinStartTS; the lease
// ---------------------------------------------------------------------------------------------------

/// `startTSLowerLimit := oracle.GoTimeToLowerLimitStartTS(now, GCMaxWaitTime)`: transactions older than the
/// limit are not reported.
pub open spec fn lower_limit(now: int, cfg: ClientCfg) -> int { now - cfg.max_wait_time }

/// `ReportMinStartTS`'s loop: `minStartTS := now; for each start: if start > lowerLimit && start < minStartTS
/// { minStartTS = start }` — the result is the least qualifying start, or `now` when none qualifies.
pub open spec fn reports(inst: Instance, now: int, cfg: ClientCfg, v: int) -> bool {
    &&& v <= now
    &&& forall|t: int| #[trigger] inst.txns.contains(t) && t > lower_limit(now, cfg) && t < now ==> v <= t
    &&& v == now || (inst.txns.contains(v) && v > lower_limit(now, cfg))
}

/// `storeMinStartTS`: `PutKVToEtcd(.., clientv3.WithLease(is.session.Lease()))` — the put is under the session's
/// lease; without a live session the put does not land (ledger L3).
pub open spec fn store_min_start_ts(etcd: Etcd, i: int, inst: Instance, v: int) -> Etcd {
    if inst.session_held { etcd.insert(i, v) } else { etcd }
}

/// The lease expires: etcd removes the entry. The holder may be alive (partitioned from etcd, or paused longer
/// than the TTL): etcd's semantics, not TiDB's choice.
pub open spec fn lease_expires(etcd: Etcd, i: int) -> Etcd { etcd.remove(i) }

// ---------------------------------------------------------------------------------------------------
// gc_worker.go: calcGlobalMinStartTS, calcSafePointByMinStartTS, setGCWorkerServiceSafePoint, calcNewSafePoint
// ---------------------------------------------------------------------------------------------------

pub open spec fn max_u64() -> int { 0xffff_ffff_ffff_ffff }

/// `calcGlobalMinStartTS`: the least entry, `math.MaxUint64` with no entries (unparsable entries skipped: L4).
pub open spec fn global_min_start_ts(etcd: Etcd, g: int) -> bool {
    &&& forall|i: int| #[trigger] etcd.dom().contains(i) ==> g <= etcd[i]
    &&& (g == max_u64() && etcd.dom().is_empty()) || (exists|i: int| #[trigger] etcd.dom().contains(i) && etcd[i] == g)
}

/// `calcSafePointByMinStartTS`: `globalMinStartTS - 1` (so a pessimistic transaction's own lock is not resolved
/// away), taken when below the candidate.
pub open spec fn safe_point_by_min_start_ts(g: int, sp: int) -> int {
    let allowed = if g > 0 { g - 1 } else { g };
    if allowed < sp { allowed } else { sp }
}

/// `calcNewSafePoint`: the candidate `now - lifeTime`, clamped by the reports and by PD's service safe points
/// (`setGCWorkerServiceSafePoint`: the least of the services', `service_min`); `None` when not above the last.
pub open spec fn calc_new_safe_point(w: GcWorker, g: int, now: int, cfg: ClientCfg, service_min: int) -> Option<int> {
    let sp0 = now - cfg.life_time;
    let sp1 = safe_point_by_min_start_ts(g, sp0);
    let sp2 = if service_min < sp1 { service_min } else { sp1 };
    if w.last_safe_point is Some && sp2 <= w.last_safe_point.unwrap() { None } else { Some(sp2) }
}

/// `runGCJob`'s order, as the worker's record sees it: `resolveLocks(sp)` (every lock at or below `sp` resolved:
/// the spec's `AdvanceSafePoint` guard, the hosts' obligation — not modelled here), `saveSafePoint` (the clients'
/// caches), the wait, `deleteRanges` (out of scope), `uploadSafePointToPD` (TiKV's copy: the spec's safe point).
pub open spec fn run_gc_job(w: GcWorker, sp: int) -> GcWorker {
    GcWorker { last_safe_point: Some(sp), saved: sp, uploaded: sp }
}

// ---------------------------------------------------------------------------------------------------
// schema_validator.go: Stop, Restart, Reset, Update, Check; domain.go: the reconnection sequence
// ---------------------------------------------------------------------------------------------------

pub open spec fn validator_stop(v: Validator) -> Validator { Validator { started: false, latest_ver: 0, ..v } }

/// `Restart`: `restartSchemaVer = do.InfoSchema().SchemaMetaVersion()` after `mustReload()` — "to prevent write
/// txns using a stale schema version by aborting them before commit".
pub open spec fn validator_restart(v: Validator, current_ver: int) -> Validator {
    Validator { started: true, restart_ver: current_ver, ..v }
}

/// `Update`: the lease renewed (`latestSchemaExpire = leaseGrantTime + lease`), the version recorded.
pub open spec fn validator_update(v: Validator, lease_grant: int, cfg: ClientCfg, curr_ver: int) -> Validator {
    if !v.started { v } else { Validator { latest_ver: curr_ver, latest_expire: lease_grant + cfg.schema_lease, ..v } }
}

/// `Check(txnTS, schemaVer, relatedPhysicalTableIDs, needCheckSchema)`: stopped → `Unknown`; the transaction's
/// version below the restart version → `Fail`; below the latest → `Fail` iff a related table changed
/// (`related_changed`: `isRelatedTablesChanged`, L5); else `Unknown` past the lease, `Succ` within it.
pub open spec fn validator_check(v: Validator, txn_time: int, schema_ver: int, related_changed: bool) -> CheckResult {
    if !v.started { CheckResult::Unknown }
    else if schema_ver < v.restart_ver { CheckResult::Fail }
    else if schema_ver < v.latest_ver { if related_changed { CheckResult::Fail } else { CheckResult::Succ } }
    else if txn_time > v.latest_expire { CheckResult::Unknown }
    else { CheckResult::Succ }
}

/// `loadSchemaInLoop` on `syncer.Done()` (the etcd session lost): `Stop`, `mustRestartSyncer`, `mustReload`
/// (an `Update` with a fresh lease grant at `reload_time`, the version `current_ver`), `Restart`.
pub open spec fn reconnect(v: Validator, reload_time: int, cfg: ClientCfg, current_ver: int) -> Validator {
    let v1 = validator_stop(v);
    let v2 = Validator { started: true, ..v1 }; // `mustReload` → `Reload` → `Update` runs with the validator started again (`Reset` on a full load)
    let v3 = validator_update(v2, reload_time, cfg, current_ver);
    validator_restart(v3, current_ver)
}

// ---------------------------------------------------------------------------------------------------
// 2pc.go: execute — the checks on the commit path of a classic two-phase transaction, in order
// ---------------------------------------------------------------------------------------------------

/// `MaxTxnTimeUse = 24h`: `IsExpired(startTS, MaxTxnTimeUse)` at commit, after prewrite.
pub open spec fn max_txn_time_use() -> int { 86_400_000int }

/// The commit path: `prewriteMutations` first (no check before it), then the commit timestamp, then
/// `checkSchemaValid(commitTS, schemaVer)`, then the age check, then `commitMutations`. Whether the checks after
/// the prewrite would have let the transaction through: the validator's answer and the age.
pub open spec fn later_checks_pass(inst: Instance, commit_ts: int, start_ts: int, related_changed: bool) -> bool {
    &&& validator_check(inst.validator, commit_ts, inst.schema_ver, related_changed) is Succ
    &&& commit_ts - start_ts < max_txn_time_use()
}

// ---------------------------------------------------------------------------------------------------
// The theorems
// ---------------------------------------------------------------------------------------------------

/// [P-GC1, conditional] While an instance's session holds, every transaction it runs that is younger than
/// `tidb_gc_max_wait_time` is above any safe point the GC worker computes from the reports: the instance's entry
/// is at most the transaction's start, the global minimum at most the entry, and the safe point below the
/// minimum.
pub proof fn theorem_report_protects(inst: Instance, i: int, now_r: int, cfg: ClientCfg, v: int, etcd0: Etcd, etcd1: Etcd,
    t: int, g: int, w: GcWorker, now_g: int, service_min: int)
    requires
        inst.session_held, reports(inst, now_r, cfg, v), etcd1 == store_min_start_ts(etcd0, i, inst, v),
        inst.txns.contains(t), t > lower_limit(now_r, cfg), t < now_r, t > 0, // a TSO timestamp
        global_min_start_ts(etcd1, g),
        calc_new_safe_point(w, g, now_g, cfg, service_min) is Some,
    ensures calc_new_safe_point(w, g, now_g, cfg, service_min).unwrap() < t,
{
    assert(v <= t);
    assert(etcd1.dom().contains(i) && etcd1[i] == v);
    assert(g <= v);
    // the clamp: `allowed = g - 1 < t` (or `g <= 0 < t`), and the result is at most `allowed`
    let sp0 = now_g - cfg.life_time;
    let allowed = if g > 0 { g - 1 } else { g };
    assert(allowed < t);
    assert(safe_point_by_min_start_ts(g, sp0) <= allowed);
    assert(safe_point_by_min_start_ts(g, sp0) < t);
}

/// [P-GC1 fails without the session] The lapse witness. Instance A runs transaction `t` and reported it; A's
/// session lapses (A alive, its entry gone); the GC worker's next round, with no entry below `now - lifeTime`,
/// computes a safe point at or above `t` and publishes it (the spec's `AdvanceSafePoint`, enabled: no lock
/// stands); A reconnects (`loadSchemaInLoop`: the validator stopped, the schema reloaded, the validator
/// restarted at the unchanged version) and its committer runs `execute`: the first thing it issues is
/// `Prewrite { t, k }`, which the spec refuses (`t <= safe_point`); and had the prewrite been taken, the
/// committer's later checks — the schema validator (`Succ`: no DDL happened, the lease was just renewed) and the
/// 24 h age limit — would have let the commit through. No server check exists (gc.md §3.4); the hosts take
/// `begun(env, t)`, which no longer holds, as the prewrite's arrival premise.
pub proof fn theorem_lapse_witness()
    ensures ({
        let cfg = ClientCfg { life_time: 600_000, max_wait_time: 86_400_000, schema_lease: 45_000 };
        let c: Config = Map::empty().insert(1000int, Intent { primary: 1, keys: Set::empty().insert(1), data_keys: Set::empty().insert(1), initial_floor: 1001, deletes: Set::empty(), lockable: Set::empty().insert(1) });
        let a0 = Instance { txns: Set::empty().insert(1000), session_held: true, schema_ver: 7,
            validator: Validator { started: true, restart_ver: 0, latest_ver: 7, latest_expire: 1_045_000 } };
        // A reports at 1_000_500 while its session holds: the entry is `t`
        let etcd1 = store_min_start_ts(Map::empty(), 0, a0, 1000);
        // the session lapses
        let etcd2 = lease_expires(etcd1, 0);
        let a1 = Instance { session_held: false, ..a0 };
        // B's round at 1_700_000: no entry, the candidate stands
        let w0 = GcWorker { last_safe_point: Some(0), saved: 0, uploaded: 0 };
        let sp = calc_new_safe_point(w0, max_u64(), 1_700_000, cfg, max_u64());
        // the spec: `t` begun, no lock; the advance enabled; the prewrite refused
        let s1 = apply(c, initial(), Action::Begin { txn: 1000 });
        let s2 = apply(c, s1, Action::AdvanceSafePoint { sp: sp.unwrap() });
        // A reconnects at 1_700_100 and runs `execute` (the schema version unchanged: 7)
        let a2 = Instance { validator: reconnect(a1.validator, 1_700_100, cfg, 7), ..a1 };
        &&& reports(a0, 1_000_500, cfg, 1000)
        &&& etcd1 == Map::<int, int>::empty().insert(0, 1000)
        &&& etcd2 == Map::<int, int>::empty()
        &&& global_min_start_ts(etcd2, max_u64())
        &&& sp == Some(1_100_000int)
        &&& config_ok(c)
        &&& enabled(c, initial(), Action::Begin { txn: 1000 })
        &&& enabled(c, s1, Action::AdvanceSafePoint { sp: 1_100_000 })
        &&& !enabled(c, s2, Action::Prewrite { txn: 1000, key: 1 })
        &&& later_checks_pass(a2, 1_700_200, 1000, false)
    }),
{
    let cfg = ClientCfg { life_time: 600_000, max_wait_time: 86_400_000, schema_lease: 45_000 };
    let c: Config = Map::empty().insert(1000int, Intent { primary: 1, keys: Set::empty().insert(1), data_keys: Set::empty().insert(1), initial_floor: 1001, deletes: Set::empty(), lockable: Set::empty().insert(1) });
    let a0 = Instance { txns: Set::empty().insert(1000), session_held: true, schema_ver: 7,
        validator: Validator { started: true, restart_ver: 0, latest_ver: 7, latest_expire: 1_045_000 } };
    assert(reports(a0, 1_000_500, cfg, 1000)) by {
        assert forall|t: int| #[trigger] a0.txns.contains(t) && t > lower_limit(1_000_500, cfg) && t < 1_000_500 implies 1000 <= t by { assert(t == 1000); }
    }
    let etcd1 = store_min_start_ts(Map::empty(), 0, a0, 1000);
    assert(etcd1 =~= Map::<int, int>::empty().insert(0, 1000));
    let etcd2 = lease_expires(etcd1, 0);
    assert(etcd2 =~= Map::<int, int>::empty());
    assert(global_min_start_ts(etcd2, max_u64()));
    let w0 = GcWorker { last_safe_point: Some(0), saved: 0, uploaded: 0 };
    let sp = calc_new_safe_point(w0, max_u64(), 1_700_000, cfg, max_u64());
    assert(safe_point_by_min_start_ts(max_u64(), 1_100_000) == 1_100_000);
    assert(sp == Some(1_100_000int));
    assert(config_ok(c)) by {
        assert forall|t: int| #![auto] c.dom().contains(t) implies t > 0 && c[t].keys.contains(c[t].primary)
            && c[t].data_keys.subset_of(c[t].keys) && c[t].initial_floor > t && c[t].deletes.subset_of(c[t].data_keys) by { assert(t == 1000); }
    }
    let s0 = initial();
    assert(enabled(c, s0, Action::Begin { txn: 1000 }));
    let s1 = apply(c, s0, Action::Begin { txn: 1000 });
    assert(s1.locks =~= Map::<int, int>::empty());
    assert(enabled(c, s1, Action::AdvanceSafePoint { sp: 1_100_000 }));
    let s2 = apply(c, s1, Action::AdvanceSafePoint { sp: 1_100_000 });
    assert(s2.safe_point == 1_100_000);
    assert(!(1000 > s2.safe_point));
    assert(!prewrite_ok(c, s2, 1000, 1));
    assert(!enabled(c, s2, Action::Prewrite { txn: 1000, key: 1 }));
    let a1 = Instance { session_held: false, ..a0 };
    let a2 = Instance { validator: reconnect(a1.validator, 1_700_100, cfg, 7), ..a1 };
    assert(a2.validator.started && a2.validator.restart_ver == 7 && a2.validator.latest_ver == 7 && a2.validator.latest_expire == 1_745_100);
    assert(validator_check(a2.validator, 1_700_200, 7, false) is Succ);
    assert(later_checks_pass(a2, 1_700_200, 1000, false));
}

} // verus!
