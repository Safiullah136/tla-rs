//! [T0] The ghost log of one TiKV node, spec side (docs/ghost-log/tikv/roadmap.md §3.1–§3.4).
//!
//! The spec (`model.rs`) is global: one `State` for every key, every transaction and the TSO's clock. No
//! single store holds that state, and requests reach a store in an order unrelated to their timestamps,
//! so the nodes of the composition are the stores **and one environment node** (the TSO and the
//! clients), each holding a *projection* of the spec's state (`Proj`): a store holds the per-key fields
//! of the keys it hosts and the per-transaction fields of the transactions whose primary it hosts; the
//! environment node holds the clock, the snapshots, the commit tickets, the cancellations, the bypass
//! authorizations and each transaction's initial commit floor. The spec's `lower[t]` belongs to no
//! projection: it is derived, `max(initial_floor[t], pushed[t])` (`compose.rs`).
//!
//! A node's log records its own actions as closed segments whose label is the spec action plus the
//! **evidence** the request carried (`Ev`): the facts of the guard that live outside the node's
//! projection, which the composition checks against the global state (`admits`) and which the local
//! certificate takes as given. `action_holds` is the local certificate (`local_cert`): the local guard
//! with evidence in place of the non-local facts, and the post-state equal to the action's effect on the
//! projection (the frame is implied: `local_apply` is a function). Actions not yet carried by the line
//! are not supported (`supported` is false of them): a log cannot certify them, and the gate widens
//! with the steps of the roadmap (§5).
//!
//! Fields are per key, per transaction or per record, never a whole map: a certificate computed on an
//! older snapshot must not overwrite another command's entry when it takes effect (roadmap §3.4).
use vstd::prelude::*;
use super::model::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry as CEntry, replay_from, fully_closed as cfully_closed,
    lemma_empty_log_refines_from};
use crate::protocol::ghost_log_local::{LocalInv, group_ok_from, seg_state_from, seg_sends, seg_dsts_ok,
    lemma_group_open_from, lemma_group_set_from, lemma_group_close_from, lemma_routed_empty};

verus! {

// ---------------------------------------------------------------------------------------------------
// Projections
// ---------------------------------------------------------------------------------------------------

/// One node's projection of the spec's state. A store uses the first two groups (for the keys and the
/// primaries it hosts), the environment node the third; the other fields stay at their initial values
/// (`compose.rs`'s `dinv`).
pub struct Proj {
    // ---- store projection: the keys this store hosts ----
    /// `key -> txn`: the lock on a hosted key (the spec's `locks` restricted to this store).
    pub locks: Map<int, int>,
    /// `(txn, key) -> commit ts`: an installed write record and the commit timestamp it carries. The spec
    /// has `installed: Set<(txn, key)>` and reads `commits[txn]` separately; the store knows the commit
    /// timestamp from the record itself, and `dinv` ties the two.
    pub installed: Map<(int, int), int>,
    pub rollback: Set<(int, int)>,
    pub reads: Set<Read>,
    // ---- primary-store projection: the transactions whose primary this store hosts ----
    pub commits: Map<int, int>,
    pub aborted: Set<int>,
    /// The minimum `PushMin` has raised the transaction to; absent until the first push.
    pub pushed: Map<int, int>,
    pub commit_auth: Map<int, int>,
    pub abort_auth: Set<int>,
    // ---- environment projection: the TSO and the clients ----
    pub clock: int,
    pub snapshots: Set<int>,
    pub tickets: Map<int, int>,
    pub cancelled: Set<int>,
    pub bypass: Set<(int, int)>,
    /// `Begin{t}`'s contribution to the spec's `lower[t]`.
    pub initial_floor: Map<int, int>,
}

pub open spec fn proj_init() -> Proj {
    Proj {
        locks: Map::empty(), installed: Map::empty(), rollback: Set::empty(), reads: Set::empty(),
        commits: Map::empty(), aborted: Set::empty(), pushed: Map::empty(),
        commit_auth: Map::empty(), abort_auth: Set::empty(),
        clock: 0, snapshots: Set::empty(), tickets: Map::empty(), cancelled: Set::empty(),
        bypass: Set::empty(), initial_floor: Map::empty(),
    }
}

/// One field of a projection: a single key, transaction or record, never a whole map.
pub enum Field {
    Lock(int),
    Installed(int, int),
    Rollback(int, int),
    Read(Read),
    Commit(int),
    Aborted(int),
    Pushed(int),
    CommitAuth(int),
    AbortAuth(int),
    Clock,
    Snapshot(int),
    Ticket(int),
    Cancelled(int),
    Bypass(int, int),
    InitialFloor(int),
}

/// The new value of a field: present with its payload, or removed (`None`; only a lock is ever removed).
pub type Value = Option<int>;

pub open spec fn apply_set(s: Proj, f: Field, v: Value) -> Proj {
    match f {
        Field::Lock(k) => match v {
            Some(t) => Proj { locks: s.locks.insert(k, t), ..s },
            None => Proj { locks: s.locks.remove(k), ..s },
        },
        Field::Installed(t, k) => match v {
            Some(c) => Proj { installed: s.installed.insert((t, k), c), ..s },
            None => s,
        },
        Field::Rollback(t, k) => Proj { rollback: s.rollback.insert((t, k)), ..s },
        Field::Read(r) => Proj { reads: s.reads.insert(r), ..s },
        Field::Commit(t) => match v {
            Some(c) => Proj { commits: s.commits.insert(t, c), ..s },
            None => s,
        },
        Field::Aborted(t) => Proj { aborted: s.aborted.insert(t), ..s },
        Field::Pushed(t) => match v {
            Some(m) => Proj { pushed: s.pushed.insert(t, m), ..s },
            None => s,
        },
        Field::CommitAuth(t) => match v {
            Some(c) => Proj { commit_auth: s.commit_auth.insert(t, c), ..s },
            None => s,
        },
        Field::AbortAuth(t) => Proj { abort_auth: s.abort_auth.insert(t), ..s },
        Field::Clock => match v {
            Some(ts) => Proj { clock: ts, ..s },
            None => s,
        },
        Field::Snapshot(ts) => Proj { snapshots: s.snapshots.insert(ts), ..s },
        Field::Ticket(t) => match v {
            Some(ts) => Proj { tickets: s.tickets.insert(t, ts), ..s },
            None => s,
        },
        Field::Cancelled(t) => Proj { cancelled: s.cancelled.insert(t), ..s },
        Field::Bypass(t, r) => Proj { bypass: s.bypass.insert((t, r)), ..s },
        Field::InitialFloor(t) => match v {
            Some(f) => Proj { initial_floor: s.initial_floor.insert(t, f), ..s },
            None => s,
        },
    }
}

// ---------------------------------------------------------------------------------------------------
// The composition's configuration, shared by every node (the node's own index is in `Consts`)
// ---------------------------------------------------------------------------------------------------

/// The configuration of a composed system: the spec's transaction intents, the number of stores, and
/// which store hosts each key. Node `n` is the environment.
pub struct TCfg {
    pub c: Config,
    pub n: int,
    pub home: Map<int, int>,
}

pub open spec fn tcfg_ok(cfg: TCfg) -> bool {
    &&& config_ok(cfg.c)
    &&& cfg.n >= 1
    &&& forall|t: int, k: int| cfg.c.dom().contains(t) && #[trigger] cfg.c[t].keys.contains(k) ==>
        cfg.home.dom().contains(k) && 0 <= cfg.home[k] < cfg.n
}

/// Which store hosts key `k` (meaningful for hosted keys).
pub open spec fn home_of(cfg: TCfg, k: int) -> int { cfg.home[k] }

/// Which store hosts transaction `t`'s primary.
pub open spec fn primary_home(cfg: TCfg, t: int) -> int { cfg.home[cfg.c[t].primary] }

pub open spec fn is_env(cfg: TCfg, i: int) -> bool { i == cfg.n }

// ---------------------------------------------------------------------------------------------------
// Labels: the action, and the evidence the request carried
// ---------------------------------------------------------------------------------------------------

/// The facts of an action's guard that live outside the acting node's projection, as the request
/// carried them. The composition's `admits` checks them against the global state; the local certificate
/// takes them as given. Only the fields an action uses are meaningful for it.
pub struct Ev {
    /// `lower[t]` exists: `Begin{t}` has happened (the request's `start_ts` is the evidence).
    pub begun: bool,
    /// The transaction is aborted or cancelled (a resolver's or the client's knowledge).
    pub decided_against: bool,
}

pub open spec fn no_ev() -> Ev { Ev { begun: false, decided_against: false } }

/// The label of a closed segment: the spec action and the evidence.
pub struct TLabel {
    pub action: Action,
    pub ev: Ev,
}

/// A passive host mark: a request's evidence as it arrived (for the causal schedule to read; it positions
/// no environment action, roadmap §3.1), a snapshot taken, a batch's effect, a reply.
pub enum TMark {
    Evidence(Action),
    SnapshotTaken,
    Applied,
    Replied,
}

/// The actions the line carries so far (roadmap §5): T0 supports `Begin`, `Snapshot` and `Prewrite`.
pub open spec fn supported(a: Action) -> bool {
    match a {
        Action::Begin { .. } => true,
        Action::Snapshot { .. } => true,
        Action::Prewrite { .. } => true,
        _ => false,
    }
}

/// Which node kind runs an action: the environment node for the TSO's and the clients' actions, a store
/// for the rest.
pub open spec fn env_action(a: Action) -> bool {
    match a {
        Action::Begin { .. } | Action::Snapshot { .. } | Action::IssueCommit { .. }
        | Action::Cancel { .. } | Action::AuthorizeBypass { .. } | Action::Stutter => true,
        _ => false,
    }
}

/// The store an action belongs to (its key's home, or its transaction's primary home).
pub open spec fn action_home(cfg: TCfg, a: Action) -> int {
    match a {
        Action::Prewrite { key, .. } | Action::ResolveCommit { key, .. } | Action::ResolveAbort { key, .. } => home_of(cfg, key),
        Action::ReadKey { read } | Action::ReadThrough { read } => home_of(cfg, read.key),
        Action::CommitPrimary { txn } | Action::AbortPrimary { txn } | Action::PushMin { txn, .. }
        | Action::ObserveStatus { txn } => primary_home(cfg, txn),
        _ => cfg.n,
    }
}

// ---------------------------------------------------------------------------------------------------
// The local certificate: guard with evidence, effect on the projection
// ---------------------------------------------------------------------------------------------------

/// The guard of action `a` on node `i`'s projection `s`, with the non-local facts replaced by the
/// evidence `ev` (roadmap §3.4). Mirrors `model::enabled` clause by clause.
pub open spec fn local_guard(cfg: TCfg, i: int, s: Proj, ev: Ev, a: Action) -> bool {
    let c = cfg.c;
    match a {
        Action::Begin { txn: t } => is_env(cfg, i) && c.dom().contains(t) && t > s.clock,
        Action::Snapshot { ts } => is_env(cfg, i) && ts > s.clock,
        Action::Prewrite { txn: t, key: k } => {
            &&& !is_env(cfg, i) && c.dom().contains(t) && c[t].keys.contains(k) && home_of(cfg, k) == i
            &&& ev.begun                                   // `s.lower.dom().contains(t)`: evidence
            &&& !s.locks.dom().contains(k)                 // local
            &&& !s.installed.dom().contains((t, k))         // local
            &&& (!s.rollback.contains((t, k))               // local, or evidence of the decision against `t`
                || (ev.decided_against && k != c[t].primary))
            // every installed version of `k` committed before `t`: local, from the commit timestamps the
            // records carry (`dinv` ties them to the spec's `commits`)
            &&& forall|u: int| s.installed.dom().contains((u, k)) ==> #[trigger] s.installed[(u, k)] < t
        },
        _ => false,
    }
}

/// The effect of action `a` on the acting node's projection (the spec's `apply`, restricted).
pub open spec fn local_apply(cfg: TCfg, s: Proj, a: Action) -> Proj {
    let c = cfg.c;
    match a {
        Action::Begin { txn: t } => Proj {
            clock: t, initial_floor: s.initial_floor.insert(t, c[t].initial_floor),
            snapshots: s.snapshots.insert(t), ..s
        },
        Action::Snapshot { ts } => Proj { clock: ts, snapshots: s.snapshots.insert(ts), ..s },
        Action::Prewrite { txn: t, key: k } => Proj { locks: s.locks.insert(k, t), ..s },
        _ => s,
    }
}

/// The fields a supported action writes, as the log records them (one `Set` per field).
pub open spec fn local_sets(cfg: TCfg, a: Action) -> Seq<(Field, Value)> {
    let c = cfg.c;
    match a {
        Action::Begin { txn: t } => seq![
            (Field::Clock, Some(t)),
            (Field::InitialFloor(t), Some(c[t].initial_floor)),
            (Field::Snapshot(t), Some(0int)),
        ],
        Action::Snapshot { ts } => seq![(Field::Clock, Some(ts)), (Field::Snapshot(ts), Some(0int))],
        Action::Prewrite { txn: t, key: k } => seq![(Field::Lock(k), Some(t))],
        _ => Seq::empty(),
    }
}

/// The local certificate of one action: supported, guarded, and the post-projection is its effect
/// (which fixes the frame: nothing else of the projection changes).
pub open spec fn local_cert(cfg: TCfg, i: int, s: Proj, s_: Proj, label: TLabel) -> bool {
    &&& supported(label.action)
    &&& local_guard(cfg, i, s, label.ev, label.action)
    &&& s_ == local_apply(cfg, s, label.action)
}

// ---------------------------------------------------------------------------------------------------
// The protocol, for the core
// ---------------------------------------------------------------------------------------------------

/// The node log's protocol. `Consts` is the configuration with the node's own index: a store's log can
/// only certify its own keys' actions, the environment node's only the TSO's and the clients'.
pub struct TikvP;

impl LogProtocol for TikvP {
    type State = Proj;
    type Field = Field;
    type Value = Value;
    type Label = TLabel;
    type Msg = ();
    type Consts = (TCfg, int);
    type Mark = TMark;

    open spec fn init() -> Proj { proj_init() }
    open spec fn apply(s: Proj, f: Field, v: Value) -> Proj { apply_set(s, f, v) }
    open spec fn enabled(s: Proj, e: CEntry<Self>) -> bool { true }
    open spec fn action_holds(label: TLabel, s: Proj, s_: Proj, c: (TCfg, int), sent: Seq<()>) -> bool {
        local_cert(c.0, c.1, s, s_, label)
    }
    open spec fn init_ok(s: Proj, c: (TCfg, int)) -> bool { s == proj_init() }
    open spec fn next(s: Proj, s_: Proj, c: (TCfg, int)) -> bool {
        exists|label: TLabel| #[trigger] local_cert(c.0, c.1, s, s_, label)
    }
    proof fn lemma_init_ok(c: (TCfg, int)) {}
    proof fn lemma_action_next(label: TLabel, s: Proj, s_: Proj, c: (TCfg, int), sent: Seq<()>) {
        assert(local_cert(c.0, c.1, s, s_, label));
    }
}

/// The shape conditions are structural here: a segment opens with a `Tick`, its evidence is in the label,
/// and nothing is sent (the stores do not message each other in the model; replies are marks).
impl LocalInv for TikvP {
    open spec fn label_compatible(label: TLabel, trigger: Option<CEntry<Self>>) -> bool { true }
    open spec fn dst_ok(label: TLabel, trigger: Option<CEntry<Self>>, dst: int) -> bool { true }
}

/// A record of a node's log.
pub type Entry = CEntry<TikvP>;

/// The projection the log reaches from the initial projection.
pub open spec fn replay(log: Seq<Entry>) -> Proj {
    replay_from::<TikvP>(proj_init(), log)
}

/// What node `i` certifies: every closed segment is one supported action's local certificate, with the
/// library's shape conditions.
pub open spec fn log_inv(cfg: TCfg, i: int, log: Seq<Entry>) -> bool {
    group_ok_from::<TikvP>(proj_init(), log, (cfg, i))
}

pub open spec fn fully_closed(log: Seq<Entry>) -> bool {
    cfully_closed::<TikvP>(log)
}

pub proof fn lemma_empty_log(cfg: TCfg, i: int)
    ensures log_inv(cfg, i, Seq::<Entry>::empty()), fully_closed(Seq::<Entry>::empty()),
        replay(Seq::<Entry>::empty()) == proj_init(),
{
    lemma_empty_log_refines_from::<TikvP>(proj_init(), (cfg, i));
    lemma_routed_empty::<TikvP>();
}

// ---------------------------------------------------------------------------------------------------
// One segment: open, the action's writes, close
// ---------------------------------------------------------------------------------------------------

pub open spec fn apply_sets(s: Proj, fs: Seq<(Field, Value)>) -> Proj
    decreases fs.len(),
{
    if fs.len() == 0 { s } else { apply_set(apply_sets(s, fs.drop_last()), fs.last().0, fs.last().1) }
}

pub open spec fn push_sets(log: Seq<Entry>, fs: Seq<(Field, Value)>) -> Seq<Entry>
    decreases fs.len(),
{
    if fs.len() == 0 { log } else { push_sets(log, fs.drop_last()).push(Entry::Set(fs.last().0, fs.last().1)) }
}

/// The log after one segment for `label`: `Tick`, the action's writes, `Close(label)`.
pub open spec fn action_seg(cfg: TCfg, log: Seq<Entry>, label: TLabel) -> Seq<Entry> {
    push_sets(log.push(Entry::Tick), local_sets(cfg, label.action)).push(Entry::Close(label))
}

proof fn lemma_push_sets(cfg: TCfg, i: int, log: Seq<Entry>, fs: Seq<(Field, Value)>)
    requires log_inv(cfg, i, log),
    ensures
        log_inv(cfg, i, push_sets(log, fs)),
        push_sets(log, fs).len() == log.len() + fs.len(),
        replay(push_sets(log, fs)) == apply_sets(replay(log), fs),
        seg_state_from::<TikvP>(proj_init(), push_sets(log, fs)) == seg_state_from::<TikvP>(proj_init(), log),
        seg_sends::<TikvP>(push_sets(log, fs)) == seg_sends::<TikvP>(log),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let l1 = push_sets(log, fs.drop_last());
        lemma_push_sets(cfg, i, log, fs.drop_last());
        lemma_group_set_from::<TikvP>(proj_init(), l1, fs.last().0, fs.last().1, (cfg, i));
    }
}

/// The writes of a supported action produce its effect.
pub proof fn lemma_local_sets(cfg: TCfg, s: Proj, a: Action)
    requires supported(a),
    ensures apply_sets(s, local_sets(cfg, a)) == local_apply(cfg, s, a),
{
    let fs = local_sets(cfg, a);
    match a {
        Action::Begin { txn: t } => {
            let f1 = fs.drop_last();
            let f0 = f1.drop_last();
            assert(f0.drop_last() =~= Seq::<(Field, Value)>::empty());
            assert(apply_sets(s, f0.drop_last()) == s);
            assert(f0.last() == fs[0] && f1.last() == fs[1] && fs.last() == fs[2]);
            let s1 = apply_set(s, Field::Clock, Some(t));
            let s2 = apply_set(s1, Field::InitialFloor(t), Some(cfg.c[t].initial_floor));
            let s3 = apply_set(s2, Field::Snapshot(t), Some(0int));
            assert(apply_sets(s, f0) == s1);
            assert(apply_sets(s, f1) == s2);
            assert(apply_sets(s, fs) == s3);
            assert(s3 == local_apply(cfg, s, a));
        },
        Action::Snapshot { ts } => {
            let f0 = fs.drop_last();
            assert(f0.drop_last() =~= Seq::<(Field, Value)>::empty());
            assert(apply_sets(s, f0.drop_last()) == s);
            assert(f0.last() == fs[0] && fs.last() == fs[1]);
            let s1 = apply_set(s, Field::Clock, Some(ts));
            let s2 = apply_set(s1, Field::Snapshot(ts), Some(0int));
            assert(apply_sets(s, f0) == s1);
            assert(apply_sets(s, fs) == s2);
            assert(s2 == local_apply(cfg, s, a));
        },
        Action::Prewrite { txn: t, key: k } => {
            assert(fs.drop_last() =~= Seq::<(Field, Value)>::empty());
            assert(apply_sets(s, fs.drop_last()) == s);
            assert(fs.last() == fs[0]);
            assert(apply_sets(s, fs) == apply_set(s, Field::Lock(k), Some(t)));
        },
        _ => {},
    }
}

/// Appending one certified segment keeps the node's certificate: the action is supported and its local
/// guard holds, with the request's evidence, on the projection the log has reached.
pub proof fn lemma_action_seg(cfg: TCfg, i: int, log: Seq<Entry>, label: TLabel)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        supported(label.action),
        local_guard(cfg, i, replay(log), label.ev, label.action),
    ensures
        log_inv(cfg, i, action_seg(cfg, log, label)),
        fully_closed(action_seg(cfg, log, label)),
        replay(action_seg(cfg, log, label)) == local_apply(cfg, replay(log), label.action),
{
    let s0 = proj_init();
    let c = (cfg, i);
    let l1 = log.push(Entry::Tick);
    lemma_group_open_from::<TikvP>(s0, log, Entry::Tick, c);
    let fs = local_sets(cfg, label.action);
    lemma_push_sets(cfg, i, l1, fs);
    let l2 = push_sets(l1, fs);
    lemma_local_sets(cfg, replay(log), label.action);
    assert(replay(l2) == local_apply(cfg, replay(log), label.action));
    assert(seg_state_from::<TikvP>(s0, l2) == replay(log));
    assert(TikvP::action_holds(label, seg_state_from::<TikvP>(s0, l2), replay_from::<TikvP>(s0, l2), c, seg_sends::<TikvP>(l2)));
    assert(seg_dsts_ok::<TikvP>(l2, label));
    lemma_group_close_from::<TikvP>(s0, l2, label, c);
}

/// A passive mark keeps the certificate (it is not an event of any segment, roadmap §3.1).
pub proof fn lemma_mark(cfg: TCfg, i: int, log: Seq<Entry>, m: TMark)
    requires log_inv(cfg, i, log), fully_closed(log),
    ensures
        log_inv(cfg, i, log.push(Entry::Mark(m))),
        fully_closed(log.push(Entry::Mark(m))),
        replay(log.push(Entry::Mark(m))) == replay(log),
{
    crate::protocol::ghost_log_local::lemma_push_mark_from::<TikvP>(proj_init(), log, m, (cfg, i));
    crate::protocol::ghost_log_local::lemma_routed_push_non_close::<TikvP>(log, Entry::Mark(m));
}

} // verus!
