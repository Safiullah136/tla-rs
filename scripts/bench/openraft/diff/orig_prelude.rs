//! [O6] The original's side of the differential driver: the names `common.rs` uses, over openraft's own
//! types at the pinned commit, and the few calls whose shape the port changed (port-audit.md §12).
#![allow(unused_qualifications)]

pub(crate) use std::sync::Arc;

pub(crate) use crate::Config;
pub(crate) use crate::EmptyNode;
pub(crate) use crate::EntryPayload;
pub(crate) use crate::Membership;
pub(crate) use crate::ServerState;
pub(crate) use crate::config::RuntimeConfig;
pub(crate) use crate::core::ApplyResult;
pub(crate) use crate::core::ClientResponderQueue;
pub(crate) use crate::core::PendingReadDeadlineNotifier;
pub(crate) use crate::core::PendingReadQueue;
pub(crate) use crate::core::diff_core::OrigCore;
pub(crate) use crate::core::runtime_stats::RuntimeStats;
pub(crate) use crate::core::sm;
pub(crate) use crate::engine::EngineConfig;
pub(crate) use crate::entry::RaftEntry;
pub(crate) use crate::progress::inflight_id::InflightId;
pub(crate) use crate::progress::stream_id::StreamId;
pub(crate) use crate::raft_state::LogStateReader;
pub(crate) use crate::raft_state::RaftState;
pub(crate) use crate::raft_state::io_state::IOState;
pub(crate) use crate::type_config::TypeConfigExt;
pub(crate) use crate::utime::Leased;
pub(crate) use crate::vote::RaftLeaderId;
pub(crate) use crate::vote::RaftVote;
pub(crate) use crate::vote::raft_vote::RaftVoteExt;
pub(crate) use crate::RaftTypeConfig;
pub(crate) use crate::OptionalSend;
pub(crate) use crate::AsyncRuntime;
pub(crate) use crate::async_runtime::OneshotSender;

/// The type configuration of the port (type_config_impl.rs), spelled over openraft's own types.
#[derive(Debug, Clone, Copy, Default, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct DC;

impl RaftTypeConfig for DC {
    type D = u64;
    type R = ();
    type NodeId = u64;
    type Node = EmptyNode;
    type Term = u64;
    type LeaderId = crate::impls::leader_id_adv::LeaderId<u64, u64>;
    type Vote = crate::impls::Vote<Self::LeaderId>;
    type Payload = EntryPayload<u64, u64, EmptyNode>;
    type Entry = crate::type_config::alias::DefaultEntryOf<Self>;
    type AsyncRuntime = openraft_rt_tokio::TokioRuntime;
    type Responder<T>
        = crate::impls::OneshotResponder<Self, T>
    where T: OptionalSend + 'static;
    type Batch<T>
        = Vec<T>
    where T: OptionalSend + 'static;
    type ErrorSource = anyerror::AnyError;
}

pub(crate) type Core = OrigCore<DC, ()>;
pub(crate) type Eng = crate::engine::Engine<DC>;
pub(crate) type Command = crate::engine::Command<DC>;
pub(crate) type Cmd = Command;
pub(crate) type Condition = crate::engine::Condition<DC>;
pub(crate) type Respond = crate::engine::Respond<DC>;
pub(crate) type Notification = crate::core::notification::Notification<DC>;
pub(crate) type Noti = Notification;
pub(crate) type IOId = crate::raft_state::IOId<DC>;
pub(crate) type Payload = crate::replication::payload::Payload<DC>;
pub(crate) type LogIdRange = crate::log_id_range::LogIdRange<DC>;
pub(crate) type Progress = crate::replication::Progress<DC>;
pub(crate) type ReplicationResult = crate::replication::response::ReplicationResult<DC>;
pub(crate) type StreamAppendError = crate::raft::StreamAppendError<DC>;
pub(crate) type VoteRequest = crate::raft::VoteRequest<DC>;
pub(crate) type VoteResponse = crate::raft::VoteResponse<DC>;
pub(crate) type AppendEntriesRequest = crate::raft::AppendEntriesRequest<DC>;
pub(crate) type LogId = crate::type_config::alias::LogIdOf<DC>;
pub(crate) type Vote = crate::type_config::alias::VoteOf<DC>;
pub(crate) type CommittedVote = crate::type_config::alias::CommittedVoteOf<DC>;
pub(crate) type UncommittedVote = crate::type_config::alias::UncommittedVoteOf<DC>;
pub(crate) type Entry = crate::type_config::alias::EntryOf<DC>;
pub(crate) type Instant = crate::type_config::alias::InstantOf<DC>;
pub(crate) type VReq = VoteRequest;
pub(crate) type VResp = VoteResponse;
pub(crate) type AeReq = AppendEntriesRequest;
pub(crate) type AeRes = crate::raft::StreamAppendResult<DC>;
pub(crate) type Tx<T> = crate::type_config::alias::OneshotSenderOf<DC, T>;
pub(crate) type Rx<T> = crate::type_config::alias::OneshotReceiverOf<DC, T>;
pub(crate) type Pay = Payload;
pub(crate) type Membership0 = Membership<u64, EmptyNode>;

pub(crate) const SIDE: &str = "orig";

thread_local! {
    static RT: std::cell::RefCell<openraft_rt_tokio::TokioRuntime> = std::cell::RefCell::new(openraft_rt_tokio::TokioRuntime::new(1));
}

/// Run `f` inside a tokio runtime: the read-deadline notifier spawns its task on creation.
pub(crate) fn in_rt<T: OptionalSend>(f: impl FnOnce() -> T) -> T {
    RT.with(|rt| rt.borrow_mut().block_on(async move { f() }))
}

/// `ReplicationResult(r)` (a tuple struct: no constructor through the alias).
pub(crate) fn rep_result(r: Result<Option<LogId>, LogId>) -> ReplicationResult {
    crate::replication::response::ReplicationResult(r)
}

pub(crate) fn vclock_set_us(us: u64) {
    openraft_rt_tokio::diff_vclock::set_us(us)
}

/// An instant as microseconds of the virtual clock.
pub(crate) fn instant_us(t: &Instant) -> u64 {
    let cur = openraft_rt_tokio::diff_vclock::offset_us();
    let now = DC::now();
    if *t <= now { cur - (now - *t).as_micros() as u64 } else { cur + (*t - now).as_micros() as u64 }
}

pub(crate) fn now() -> Instant {
    DC::now()
}

pub(crate) fn oneshot<T: OptionalSend + 'static>() -> (Tx<T>, Rx<T>) {
    DC::oneshot()
}

pub(crate) fn try_recv<T: OptionalSend>(rx: &mut Rx<T>) -> Option<T> {
    rx.try_recv().ok()
}

/// A fresh node's state, as `StorageHelper::get_initial_state` builds it from an empty store.
pub(crate) fn fresh_state(id: u64) -> RaftState<DC> {
    let vote = Vote::from_leader_id(crate::type_config::alias::LeaderIdOf::<DC>::new(0, id), false);
    let io_state = IOState::new(&id.to_string(), &vote, None, None, None);
    RaftState {
        vote: Leased::new(DC::now(), std::time::Duration::default(), vote),
        log_ids: Default::default(),
        membership_state: Default::default(),
        snapshot_meta: Default::default(),
        last_inflight_id: 0,
        server_state: Default::default(),
        io_state: validit::Valid::new(io_state),
        purge_upto: None,
        progress_id_gen: Default::default(),
    }
}

pub(crate) fn new_core(id: u64, config: Arc<Config>, state: RaftState<DC>, election_timeout_ms: u64) -> Core {
    let mut ec = EngineConfig::<DC>::new(id, &config);
    ec.timer_config.election_timeout = std::time::Duration::from_millis(election_timeout_ms);
    let engine = Eng::new(state, ec);
    let (tx, _rx) = DC::mpsc(16);
    std::mem::forget(_rx);
    OrigCore {
        id,
        runtime_config: Arc::new(RuntimeConfig::new(&config)),
        engine,
        client_responders: ClientResponderQueue::new(),
        pending_reads: PendingReadQueue::default(),
        pending_read_deadline_notifier: in_rt(|| PendingReadDeadlineNotifier::spawn(tx)),
        runtime_stats: RuntimeStats::new(&config),
        metrics_recorder: None,
        config,
    }
}

/// `RaftCore::handle_append_entries_request` (lifted).
pub(crate) fn core_ae(core: &mut Core, req: AeReq, tx: Tx<AeRes>) {
    core.handle_append_entries_request(req, tx)
}

/// `RaftCore::handle_vote_request` / `handle_pre_vote_request` (host, not lifted: their text, verbatim).
pub(crate) fn core_vote_req(core: &mut Core, req: VReq, tx: Tx<VResp>, pre: bool) {
    if pre {
        let resp = core.engine.handle_pre_vote_req(req);
        core.engine.output.push_command(Command::Respond {
            when: None,
            resp: Respond::new(resp, tx),
        });
    } else {
        let resp = core.engine.handle_vote_req(req);
        let condition = Some(Condition::IOFlushed {
            io_id: IOId::new(core.engine.state.vote_ref()),
        });
        core.engine.output.push_command(Command::Respond {
            when: condition,
            resp: Respond::new(resp, tx),
        });
    }
}

/// `RaftCore::write_entries` (lifted), without responders.
pub(crate) fn core_write(core: &mut Core, payloads: Vec<EntryPayload<u64, u64, EmptyNode>>) -> bool {
    let n = payloads.len();
    let responders: Vec<Option<crate::raft::responder::core_responder::CoreResponder<DC>>> = (0..n).map(|_| None).collect();
    core.write_entries(payloads, responders).is_some()
}

/// `RaftCore::handle_initialize` (host, not lifted): initialize, then elect (no responder).
pub(crate) fn core_initialize(core: &mut Core, voters: std::collections::BTreeSet<u64>) -> bool {
    let m = Membership0::new_with_defaults(vec![voters], []);
    let ok = core.engine.initialize(m).is_ok();
    if ok {
        core.engine.elect();
    }
    ok
}

pub(crate) fn core_startup(core: &mut Core) {
    core.engine.startup()
}

pub(crate) fn core_notify(core: &mut Core, n: Noti) {
    core.handle_notification(n).unwrap()
}

/// The leader's replication targets with their matching log id and stream id (`broadcast_heartbeat`).
pub(crate) fn leader_targets(core: &Core) -> Vec<(u64, Option<LogId>, StreamId)> {
    match core.engine.leader_ref() {
        None => vec![],
        Some(l) => l.progress.iter().map(|p| (p.id, p.matching.clone(), p.data.stream_id)).collect(),
    }
}

pub(crate) fn leader_need_heartbeat(core: &Core, target: u64, now: Instant, min_interval: std::time::Duration) -> bool {
    match core.engine.leader_ref() {
        None => false,
        Some(l) => l.need_heartbeat(&target, now, min_interval),
    }
}

pub(crate) fn leader_vote(core: &Core) -> Option<CommittedVote> {
    core.engine.leader_ref().map(|l| l.committed_vote.clone())
}

pub(crate) fn session_id_of(core: &Core) -> Option<crate::replication::ReplicationSessionId<DC>> {
    let l = core.engine.leader_ref()?;
    Some(crate::replication::ReplicationSessionId::new(
        l.committed_vote.clone(),
        core.engine.state.membership_state.effective().log_id().clone(),
    ))
}

pub(crate) type SessionId = crate::replication::ReplicationSessionId<DC>;

pub(crate) fn effective_voters(core: &Core) -> Vec<u64> {
    core.engine.state.membership_state.effective().voter_ids().into_iter().collect()
}

pub(crate) fn heartbeat_min_interval(core: &Core) -> u64 {
    core.config.heartbeat_min_interval()
}

pub(crate) fn heartbeat_interval(core: &Core) -> u64 {
    core.config.heartbeat_interval
}

pub(crate) fn max_payload_entries(core: &Core) -> u64 {
    core.config.max_payload_entries
}

pub(crate) fn fail_pending_reads(core: &mut Core) {
    core.fail_pending_reads()
}

pub(crate) fn update_purged(core: &mut Core, upto: LogId) {
    core.engine.state.io_state_mut().update_purged(Some(upto));
}

pub(crate) fn sm_apply_result(since: u64, end: u64, last_applied: LogId) -> Noti {
    Notification::StateMachine {
        command_result: sm::CommandResult::new(Ok(sm::Response::Apply(ApplyResult {
            since,
            end,
            last_applied,
        }))),
    }
}

/// A one-line summary of a node's protocol state (no instants, no allocation addresses).
pub(crate) fn state_line(core: &Core) -> String {
    use display_more::DisplayOptionExt;
    let st = &core.engine.state;
    let lead = match core.engine.leader_ref() {
        None => String::from("-"),
        Some(l) => {
            let v: Vec<String> = l.progress.iter().map(|p| format!("{}:{}", p.id, p.matching.display())).collect();
            format!("[{}]", v.join(","))
        }
    };
    format!(
        "vote={} st={:?} last={} committed={} applied={} purged={} lead={} cand={} mem={}",
        st.vote_ref(),
        st.server_state,
        st.last_log_id().display(),
        st.committed().display(),
        st.io_applied().display(),
        st.io_state.purged.display(),
        lead,
        core.engine.candidate_ref().is_some(),
        st.membership_state
    )
}

/// `run_save_vote`: a non-committed vote has a candidate waiting for its own grant.
pub(crate) fn pending_vote(vote: &Vote) -> Option<UncommittedVote> {
    match vote.clone().into_vote_status() {
        crate::vote::vote_status::VoteStatus::Pending(non_committed) => Some(non_committed),
        _ => None,
    }
}

/// `spawn_parallel_vote_requests`: the candidate's vote, as the response notification carries it.
pub(crate) fn to_non_committed(vote: &Vote) -> UncommittedVote {
    vote.to_non_committed()
}

/// `RaftCore::send_satisfied_responds` (host): send the postponed responds whose condition now holds.
pub(crate) fn send_satisfied_responds(core: &mut Core) -> Vec<String> {
    let mut sent = vec![];
    let io_state = core.engine.state.io_state();
    for (phase, respond) in core.engine.output.pending_responds.drain_satisfied(io_state) {
        sent.push(format!("{}: {}", phase, respond));
        respond.send();
    }
    sent
}

/// The run's configuration: every field the port's `Config` keeps is set explicitly (the rest of the
/// original's are its defaults, with snapshots off).
pub(crate) fn make_config(max_entries: u64, pre_vote: bool, keep: u64) -> Arc<Config> {
    Arc::new(
        Config {
            cluster_name: String::from("diff"),
            election_timeout_min: 150,
            election_timeout_max: 151,
            heartbeat_interval: 50,
            max_payload_entries: max_entries,
            enable_tick: true,
            enable_heartbeat: true,
            enable_elect: true,
            enable_pre_vote: Some(pre_vote),
            max_append_entries: Some(64),
            max_in_snapshot_log_to_keep: keep,
            purge_batch_size: 1,
            quorum_loss_probe_interval: None,
            allow_log_reversion: None,
            enable_leader_restore: Some(true),
            snapshot_policy: crate::SnapshotPolicy::Never,
            ..Default::default()
        }
        .validate()
        .unwrap(),
    )
}

pub(crate) fn config_line(c: &Config) -> String {
    format!(
        "config: et=[{},{}] hb={} hb_min={} max_payload={} tick={} hb_on={} elect={} pre_vote={} max_append={} keep={} purge_batch={} probe={:?} reversion={} restore={}",
        c.election_timeout_min, c.election_timeout_max, c.heartbeat_interval, c.heartbeat_min_interval(), c.max_payload_entries,
        c.enable_tick, c.enable_heartbeat, c.enable_elect, c.get_enable_pre_vote(), c.max_append_entries(), c.max_in_snapshot_log_to_keep,
        c.purge_batch_size, c.quorum_loss_probe_interval, c.get_allow_log_reversion(), c.enable_leader_restore()
    )
}

pub(crate) fn is_leader(core: &Core) -> bool {
    core.engine.leader_ref().is_some()
}

/// `StorageHelper::get_initial_state` after a restart (no snapshot, nothing purged): the stored vote, the
/// stored log's key log ids, the two membership configs `get_membership` reads, and the state machine
/// re-applied up to the stored committed log id.
pub(crate) fn restart_state(
    id: u64,
    vote: Option<Vote>,
    key_log_ids: Vec<LogId>,
    mem_committed: (Option<LogId>, Option<Membership0>),
    mem_effective: (Option<LogId>, Option<Membership0>),
    applied: Option<LogId>,
    purged: Option<LogId>,
    snapshot: Option<SnapMeta>,
) -> RaftState<DC> {
    let vote = vote.unwrap_or_else(|| Vote::from_leader_id(crate::type_config::alias::LeaderIdOf::<DC>::new(0, id), false));
    let snap_last = snapshot.as_ref().and_then(|m| m.last_log_id.clone());
    let io_state = IOState::new(&id.to_string(), &vote, applied, snap_last, purged.clone());
    let sm = |(l, m): (Option<LogId>, Option<Membership0>)| match m {
        None => Arc::new(crate::type_config::alias::StoredMembershipOf::<DC>::default()),
        Some(m) => Arc::new(crate::type_config::alias::StoredMembershipOf::<DC>::new(l, m)),
    };
    RaftState {
        vote: Leased::new(DC::now(), std::time::Duration::default(), vote),
        log_ids: crate::engine::LogIdList::new(purged.clone(), key_log_ids),
        membership_state: crate::type_config::alias::MembershipStateOf::<DC>::new(sm(mem_committed), sm(mem_effective)),
        snapshot_meta: snapshot.unwrap_or_default(),
        last_inflight_id: 0,
        server_state: Default::default(),
        io_state: validit::Valid::new(io_state),
        purge_upto: purged,
        progress_id_gen: Default::default(),
    }
}

pub(crate) type ReadRes = Result<crate::raft::linearizable_read::Linearizer<DC>, crate::errors::LinearizableReadError<DC>>;

/// `RaftCore::handle_get_linearizer` (lifted): a linearizable read with one of three options.
pub(crate) fn core_read(core: &mut Core, kind: u64) -> Rx<ReadRes> {
    let opt = match kind {
        0 => crate::raft::linearizable_read::LinearizerOption::new(None, false),
        1 => crate::raft::linearizable_read::LinearizerOption::new(Some(std::time::Duration::from_millis(20)), true),
        _ => crate::raft::linearizable_read::LinearizerOption::new(Some(std::time::Duration::from_millis(0)), true).with_wait_timeout(std::time::Duration::from_millis(40)),
    };
    let (tx, rx) = oneshot();
    core.handle_get_linearizer(opt, tx);
    rx
}

pub(crate) fn read_res_str(r: &ReadRes) -> String {
    use display_more::DisplayOptionExt;
    match r {
        Ok(l) => format!("Ok(node={}, read_log_id={}, applied={})", l.node_id(), l.read_log_id(), l.applied().display()),
        Err(e) => format!("Err({})", e),
    }
}

/// The read-deadline notifier's job (`PendingReadDeadlineNotifier`): whether the earliest pending-read
/// deadline has passed.
pub(crate) fn read_deadline_due(core: &Core) -> bool {
    match core.pending_reads.earliest_deadline() {
        None => false,
        Some(d) => DC::now() >= d,
    }
}

/// `RaftCore::handle_external_command` (host text): `Elect`, `Heartbeat`, `TriggerTransferLeader`.
pub(crate) fn core_external(core: &mut Core, which: u64, arg: u64) -> String {
    match which {
        0 | 1 => {
            let pre_vote = which == 1;
            if core.engine.leader.is_some() {
                String::from("elect: already a leader")
            } else if core.engine.state.membership_state.is_voter_in_effective_or_committed(&core.id) {
                if pre_vote {
                    core.engine.pre_elect();
                } else {
                    core.engine.elect();
                }
                format!("elect pre_vote={}", pre_vote)
            } else {
                String::from("elect: not a voter")
            }
        }
        2 => {
            let sent = core.send_heartbeat("ExternalCommand");
            format!("heartbeat sent={}", sent)
        }
        _ => {
            core.engine.trigger_transfer_leader(arg);
            format!("transfer_leader to={}", arg)
        }
    }
}

pub(crate) type TransferReq = crate::raft::message::TransferLeaderRequest<DC>;

/// `RaftMsg::HandleTransferLeader` (host text).
pub(crate) fn core_handle_transfer_leader(core: &mut Core, req: &TransferReq) -> String {
    use display_more::DisplayOptionExt;
    if core.engine.state.vote_ref() == &req.from_leader {
        core.engine.state.vote.disable_lease();
        if core.id == req.to_node_id {
            if req.last_log_id.as_ref() > core.engine.state.last_log_id() {
                return String::from("ignore transfer: local log not up to date");
            }
            core.engine.elect_by_leadership_transfer();
            return String::from("elect by leadership transfer");
        }
        return String::from("lease disabled");
    }
    String::from("vote changed: ignored")
}

pub(crate) type SnapMeta = crate::type_config::alias::SnapshotMetaOf<DC>;
pub(crate) type SmSnap = crate::type_config::alias::SnapshotOf<DC, ()>;
pub(crate) type SnapResp = crate::raft::SnapshotResponse<DC>;
pub(crate) type LogIOId = crate::raft_state::io_state::log_io_id::LogIOId<DC>;
pub(crate) type SmCmd = sm::Command<DC, ()>;

pub(crate) fn mk_snap_meta(last_log_id: Option<LogId>, mem: (Option<LogId>, Option<Membership0>)) -> SnapMeta {
    let last_membership = match mem {
        (_, None) => Default::default(),
        (l, Some(m)) => crate::type_config::alias::StoredMembershipOf::<DC>::new(l, m),
    };
    SnapMeta { last_log_id, last_membership }
}

/// `RaftCore::trigger_snapshot` (host text: the Engine's snapshot handler).
pub(crate) fn core_trigger_snapshot(core: &mut Core) -> bool {
    core.engine.snapshot_handler().trigger_snapshot()
}

/// `RaftCore::handle_install_full_snapshot_request` (host text).
pub(crate) fn core_install_snapshot(core: &mut Core, vote: Vote, meta: SnapMeta, tx: Tx<SnapResp>) {
    let snapshot = SmSnap { meta, snapshot: () };
    core.engine.handle_install_full_snapshot(vote, snapshot, tx);
}

/// `RaftCore::run_state_machine` (host text): the IO progress a state-machine command submits.
pub(crate) fn sm_submit(core: &mut Core, command: &SmCmd) {
    if let Some(io_id) = command.get_log_progress() {
        core.engine.state.log_progress_mut().submit(io_id);
    }
    if let Some(log_id) = command.get_apply_progress() {
        core.engine.state.apply_progress_mut().submit(log_id);
    }
    if let Some(log_id) = command.get_snapshot_progress() {
        core.engine.state.snapshot_progress_mut().submit(log_id);
    }
}

pub(crate) fn sm_build_done(meta: Option<SnapMeta>) -> Noti {
    Notification::StateMachine { command_result: sm::CommandResult::new(Ok(sm::Response::BuildSnapshotDone(meta))) }
}

pub(crate) fn sm_install_done(log_io_id: LogIOId, meta: SnapMeta) -> Noti {
    Notification::StateMachine { command_result: sm::CommandResult::new(Ok(sm::Response::InstallSnapshot((log_io_id, Some(meta))))) }
}

/// The snapshot transmitter's check of the reply (`resp.vote > sender_vote`).
pub(crate) fn vote_gt(a: &Vote, b: &Vote) -> bool {
    a.as_ref_vote() > b.as_ref_vote()
}

pub(crate) fn snap_meta_str(m: &SnapMeta) -> String {
    format!("{}", m)
}

// ---- [O8-4] membership changes at the boundary ----
pub(crate) type WriteRes = crate::raft::ClientWriteResult<DC>;

/// `RaftCore::change_membership` (one step of `Raft::change_membership`; `add_learner` is `AddNodes`) or
/// `RaftCore::append_membership`, with a completion-only progress responder the simulation reads.
pub(crate) fn core_membership(core: &mut Core, kind: u64, a: u64, b: u64, retain: bool) -> (String, Rx<WriteRes>) {
    use crate::ChangeMembers;
    use crate::core::raft_msg::membership_payloads::MembershipPayloads;
    use crate::entry::RaftPayload;
    use crate::impls::ProgressResponder;
    let (tx, rx) = ProgressResponder::<DC, _>::complete_only();
    let two: std::collections::BTreeSet<u64> = [a, b].into_iter().collect();
    let one: std::collections::BTreeSet<u64> = [a].into_iter().collect();
    if kind == 5 {
        let m = Membership0::new_with_defaults(vec![two.clone()], Vec::<u64>::new());
        core.append_membership(EntryPayload::Blank.with_membership(m), vec![], tx);
        return (format!("append_membership voters={:?}", two), rx);
    }
    let changes = match kind {
        0 => ChangeMembers::AddVoterIds(one),
        1 => ChangeMembers::RemoveVoters(one),
        2 => ChangeMembers::ReplaceAllVoters(two),
        3 => ChangeMembers::AddNodes([(a, EmptyNode {})].into_iter().collect()),
        _ => ChangeMembers::RemoveNodes(one),
    };
    core.change_membership(changes, retain, vec![], MembershipPayloads::Uniform(EntryPayload::Blank), tx);
    (format!("change_membership kind={} a={} b={} retain={}", kind, a, b, retain), rx)
}

/// A write result as text (the error variants by name and key fields: the two sides' error `Display`s differ).
pub(crate) fn write_res_str(r: &WriteRes) -> String {
    use crate::error::ChangeMembershipError as E;
    use crate::error::ClientWriteError as W;
    use display_more::DisplayOptionExt;
    match r {
        Ok(resp) => format!("Ok(log_id={}, membership={})", resp.log_id, resp.membership.display()),
        Err(W::ForwardToLeader(f)) => format!("Err(ForwardToLeader leader={})", f.leader_id.display()),
        Err(W::LogEntryDiscarded(f)) => format!("Err(LogEntryDiscarded leader={})", f.leader_id.display()),
        Err(W::PreconditionFailed(_)) => String::from("Err(PreconditionFailed)"),
        Err(W::ChangeMembershipError(e)) => match e {
            E::InProgress(x) => format!("Err(InProgress committed={} membership_log_id={})", x.committed.display(), x.membership_log_id.display()),
            E::EmptyMembership(_) => String::from("Err(EmptyMembership)"),
            E::LearnerNotFound(x) => format!("Err(LearnerNotFound {})", x.node_id),
            E::UnsupportedMembershipTransition(_) => String::from("Err(UnsupportedMembershipTransition)"),
            E::UncommittedLeaderLog(x) => format!("Err(UncommittedLeaderLog committed={} leader_log_id={})", x.committed.display(), x.leader_log_id),
            E::NodeMetadataChanged(_) => String::from("Err(NodeMetadataChanged)"),
        },
    }
}

// ---- [O8-4] the client responders (`RaftCore`'s apply, purge and truncate paths; the state machine's completion) ----
pub(crate) type CoreResp = crate::raft::responder::core_responder::CoreResponder<DC>;

pub(crate) fn drain_responders_upto(core: &mut Core, index: u64) -> Vec<(u64, CoreResp)> {
    core.client_responders.drain_upto(index)
}

pub(crate) fn drain_responders_from(core: &mut Core, index: u64) -> Vec<(u64, CoreResp)> {
    core.client_responders.drain_from(index).collect()
}

pub(crate) fn responder_commit(tx: &mut CoreResp, log_id: LogId) {
    use crate::raft::responder::Responder;
    tx.on_commit(log_id)
}

pub(crate) fn responder_complete(tx: CoreResp, res: WriteRes) {
    use crate::raft::responder::Responder;
    tx.on_complete(res)
}

/// The state machine's reply for an applied entry (the unit state machine: no data; a membership entry carries its
/// membership).
pub(crate) fn write_ok(e: &Entry) -> WriteRes {
    Ok(crate::raft::ClientWriteResponse { log_id: e.log_id(), data: (), membership: e.get_membership() })
}

/// `RaftCore::current_leader`: the committed vote's leader.
pub(crate) fn current_leader(core: &Core) -> Option<u64> {
    let v = core.engine.state.vote_ref();
    if !v.is_committed() {
        return None;
    }
    Some(*v.to_leader_id().node_id())
}

/// `LogEntryDiscarded` for a responder whose entry was purged or truncated (`run_purge_log`, `run_truncate_log`).
pub(crate) fn write_discarded(core: &Core) -> WriteRes {
    let leader_id = current_leader(core);
    let leader_node = leader_id.and_then(|l| core.engine.state.membership_state.effective().get_node(&l).cloned());
    Err(crate::errors::ClientWriteError::LogEntryDiscarded(crate::errors::ForwardToLeader {
        leader_id,
        leader_node,
        reason: crate::errors::ForwardReason::NotLeader,
    }))
}

// ---- [OCH-8] what the shared driver does to a node, through the prelude (the driver's own text before: moved here
// unchanged, so that the port's side can go through its `Node`) ----
pub(crate) fn core_config(core: &Core) -> Arc<Config> {
    core.config.clone()
}

pub(crate) fn core_sched_commands(core: &mut Core, config: &Config) {
    core.engine.output.sched_commands(config)
}

pub(crate) fn core_pop_command(core: &mut Core) -> Option<Command> {
    core.engine.output.pop_command()
}

pub(crate) fn core_postpone_command(core: &mut Core, cmd: Command) -> Result<(), &'static str> {
    core.engine.output.postpone_command(cmd)
}

pub(crate) fn core_io_state(core: &Core) -> &IOState<DC> {
    &core.engine.state.io_state
}

pub(crate) fn core_next_progress_cmd(core: &Core) -> Option<Command> {
    core.engine.next_progress_driven_command()
}

pub(crate) fn core_submit_log(core: &mut Core, io_id: IOId) {
    core.engine.state.log_progress_mut().submit(io_id);
}

pub(crate) fn core_submit_apply(core: &mut Core, log_id: LogId) {
    core.engine.state.apply_progress_mut().submit(log_id);
}

pub(crate) fn core_get_log_id(core: &Core, index: u64) -> Option<LogId> {
    core.engine.state.get_log_id(index)
}

pub(crate) fn core_cluster_committed(core: &Core) -> Option<LogId> {
    core.engine.state.cluster_committed().cloned()
}
