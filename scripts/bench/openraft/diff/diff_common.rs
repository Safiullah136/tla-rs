// [O6] Differential test of the openraft port (port-audit.md §12). One deterministic cluster simulation,
// compiled twice: against the pinned original (make_orig.py) and against the port (make_port.py). Only
// `super::prelude` differs. The simulation is the host: it plays `RaftCore`'s command executor, the log
// store, the state-machine worker, the replication streams, the heartbeat workers and the network, and
// it calls the protocol code at the boundary `RaftCore` calls it (the Engine and the lifted `RaftCore`
// methods). Every command the protocol code emits, every message and every notification is printed, and
// each node's state after every step; the two traces must be byte-identical.
use super::prelude::*;
use std::collections::BTreeMap;
use std::collections::VecDeque;
use std::fmt::Write as _;
use std::time::Duration;

thread_local! {
    /// time spent inside the protocol code (the Engine and the lifted `RaftCore` methods), for the
    /// benchmark mode: the host simulation around it is the same code in both builds
    static PT_NS: std::cell::Cell<u128> = const { std::cell::Cell::new(0) };
}

/// Run `f` (a call into the protocol code) and add its wall time to `PT_NS`.
#[inline(always)]
fn pt<T>(f: impl FnOnce() -> T) -> T {
    let t0 = std::time::Instant::now();
    let r = f();
    let d = t0.elapsed().as_nanos();
    PT_NS.with(|c| c.set(c.get() + d));
    r
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn chance(&mut self, pct: u64) -> bool {
        self.below(100) < pct
    }
}

/// The scenario knobs, one row per `DIFF_CFG`.
#[derive(Clone, Copy)]
struct Knobs {
    drop_pct: u64,
    cut_pct: u64,
    crash_pct: u64,
    read_pct: u64,
    ext_pct: u64,
    snap_pct: u64,
    keep: u64,
    write_pct: u64,
    pre_vote: bool,
    max_entries: u64,
    tick_ms: u64,
    /// [O8-4] membership changes: the chance of one per write slot; the last node starts outside the membership
    mem_pct: u64,
    last_outside: bool,
}

fn knobs(cfg: u64) -> Knobs {
    let k = Knobs { drop_pct: 0, cut_pct: 0, crash_pct: 0, read_pct: 30, ext_pct: 0, snap_pct: 0, keep: 1000, write_pct: 15, pre_vote: false, max_entries: 3, tick_ms: 8, mem_pct: 0, last_outside: false };
    match cfg {
        0 => k,
        1 => Knobs { drop_pct: 5, ..k },
        2 => Knobs { cut_pct: 40, ..k },
        3 => Knobs { cut_pct: 40, pre_vote: true, ..k },
        4 => Knobs { drop_pct: 10, cut_pct: 30, pre_vote: true, write_pct: 25, ..k },
        5 => Knobs { cut_pct: 40, max_entries: 1, write_pct: 25, ..k },
        6 => Knobs { drop_pct: 20, cut_pct: 50, tick_ms: 30, ..k },
        7 => Knobs { crash_pct: 60, ..k },
        8 => Knobs { crash_pct: 60, cut_pct: 40, pre_vote: true, ..k },
        9 => Knobs { crash_pct: 90, drop_pct: 10, cut_pct: 40, write_pct: 25, ..k },
        10 => Knobs { ext_pct: 60, ..k },
        11 => Knobs { ext_pct: 60, crash_pct: 60, cut_pct: 40, pre_vote: true, drop_pct: 5, ..k },
        12 => Knobs { snap_pct: 60, keep: 2, cut_pct: 40, ..k },
        13 => Knobs { snap_pct: 60, keep: 2, cut_pct: 40, crash_pct: 60, drop_pct: 5, pre_vote: true, ..k },
        // [O8-4] membership changes (`change_membership` joint and single-step, learners, `append_membership`)
        14 => Knobs { mem_pct: 50, last_outside: true, ..k },
        15 => Knobs { mem_pct: 50, last_outside: true, crash_pct: 60, cut_pct: 40, drop_pct: 5, pre_vote: true, ..k },
        16 => Knobs { mem_pct: 50, last_outside: true, snap_pct: 60, keep: 2, cut_pct: 40, ..k },
        _ => Knobs { mem_pct: 50, last_outside: true, snap_pct: 60, keep: 2, cut_pct: 40, crash_pct: 60, drop_pct: 5, pre_vote: true, ..k },
    }
}

/// What an AppendEntries request was sent for, so its reply reaches the right worker.
#[derive(Clone)]
enum AeCtx {
    Stream { stream_id: StreamId, inflight_id: Option<InflightId>, time: Instant },
    Heartbeat { stream_id: StreamId, time: Instant, matching: Option<LogId> },
}

enum Msg {
    VoteReq { from: u64, to: u64, req: VReq, pre: bool },
    VoteResp { from: u64, to: u64, resp: VResp, cand: UncommittedVote, pre: bool },
    AeReq { from: u64, to: u64, req: AeReq, ctx: AeCtx },
    AeResp { from: u64, to: u64, res: AeRes, ctx: AeCtx },
    Transfer { from: u64, to: u64, req: TransferReq },
    Snap { from: u64, to: u64, vote: Vote, meta: SnapMeta, entries: Vec<Entry>, stream_id: StreamId, inflight_id: InflightId, time: Instant },
    SnapResp { from: u64, to: u64, resp: SnapResp, sender_vote: Vote, meta: SnapMeta, stream_id: StreamId, inflight_id: InflightId, time: Instant },
}

enum Wait {
    Snap { node: u64, to: u64, rx: Rx<SnapResp>, sender_vote: Vote, meta: SnapMeta, stream_id: StreamId, inflight_id: InflightId, time: Instant },
    Read { node: u64, rid: u64, rx: Rx<ReadRes> },
    /// [O8-4] a membership request's completion (`ProgressResponder`)
    Write { node: u64, wid: u64, rx: Rx<WriteRes> },
    Vote { node: u64, to: u64, rx: Rx<VResp>, cand: UncommittedVote, pre: bool },
    Ae { node: u64, to: u64, rx: Rx<AeRes>, ctx: AeCtx },
}

/// A replication stream (`ReplicationCore` + `StreamState`), reduced to what reaches the Engine.
struct Stream {
    stream_id: StreamId,
    leader_vote: CommittedVote,
    payload: Option<Pay>,
    inflight_id: Option<InflightId>,
    remote_matched: Option<LogId>,
    /// a snapshot to send (`ReplicateSnapshot`): its inflight id
    snap: Option<InflightId>,
}

/// A state-machine worker job (`sm::Worker`).
enum SmJob {
    Apply(LogId, LogId, Vec<(u64, CoreResp)>),
    Build,
    Install(LogIOId, SnapMeta),
}

enum Io {
    /// a log write: its IO id and the entries, durable once flushed
    Log(IOId, Vec<Entry>),
}

struct Node {
    id: u64,
    core: Core,
    /// the log store: entries by index (visible on submission, as openraft's stores are)
    log: Vec<Entry>,
    purged: Option<LogId>,
    vote: Option<Vote>,
    committed: Option<LogId>,
    /// the durable log: what survives a crash (flushed appends; truncations and purges are synchronous)
    durable: Vec<Entry>,
    /// submitted log writes, flushed in order
    io: VecDeque<Io>,
    /// state-machine commands, run in order
    sm: VecDeque<SmJob>,
    /// the state machine: every entry applied, in order (a snapshot install replaces it)
    applied: Vec<Entry>,
    /// the current snapshot (durable) and the entries it holds
    snapshot: Option<(SnapMeta, Vec<Entry>)>,
    noti: VecDeque<Noti>,
    streams: BTreeMap<u64, Stream>,
    /// the committed log id the replication streams last saw (`io_broadcast.committed`)
    bcast_committed: Option<LogId>,
}

struct Sim {
    rng: Rng,
    k: Knobs,
    nodes: Vec<Node>,
    net: Vec<Msg>,
    waits: Vec<Wait>,
    now_us: u64,
    ticks: u64,
    next_val: u64,
    next_read: u64,
    next_mem: u64,
    cut: Vec<bool>,
    stats: BTreeMap<String, u64>,
    /// snapshot contents by meta (a snapshot's entries are the sender's applied prefix)
    snap_data: BTreeMap<String, Vec<Entry>>,
    quiet: bool,
    out: String,
}

fn ent(e: &Entry) -> String {
    format!("{}", e)
}

impl Sim {
    fn log(&mut self, s: String) {
        if self.quiet {
            return;
        }
        self.out.push_str(&s);
        self.out.push('\n');
    }

    fn node_entry(n: &Node, index: u64) -> Option<Entry> {
        let base = match &n.purged {
            None => 0,
            Some(p) => p.index + 1,
        };
        if index < base {
            return None;
        }
        n.log.get((index - base) as usize).cloned()
    }

    fn last_log_id(n: &Node) -> Option<LogId> {
        match n.log.last() {
            Some(e) => Some(e.log_id()),
            None => n.purged.clone(),
        }
    }

    // ---- the command executor (`RaftCore::run_engine_commands`) ----

    fn run_commands(&mut self, i: usize) {
        for r in pt(|| send_satisfied_responds(&mut self.nodes[i].core)) {
            self.log(format!("  n{} respond {}", self.nodes[i].id, r));
        }
        loop {
            let cfg = self.nodes[i].core.config.clone();
            pt(|| self.nodes[i].core.engine.output.sched_commands(&cfg));
            let Some(cmd) = pt(|| self.nodes[i].core.engine.output.pop_command()) else {
                break;
            };
            if let Some(c) = pt(|| cmd.condition()) {
                if !pt(|| c.is_met(&self.nodes[i].core.engine.state.io_state)) {
                    self.log(format!("  n{} postpone {}", self.nodes[i].id, cmd));
                    if pt(|| self.nodes[i].core.engine.output.postpone_command(cmd)).is_ok() {
                        continue;
                    }
                    break;
                }
            }
            self.run_command(i, cmd);
        }
        while let Some(cmd) = pt(|| self.nodes[i].core.engine.next_progress_driven_command()) {
            self.run_command(i, cmd);
        }
        self.poll_waits();
    }

    fn run_command(&mut self, i: usize, cmd: Cmd) {
        let id = self.nodes[i].id;
        let line = format!("{}", cmd);
        let kind = String::from(line.split(|c: char| c == ':' || c == ' ').next().unwrap_or(""));
        self.stat(&format!("cmd.{}", kind));
        self.log(format!("  n{} cmd {}", id, line));
        match cmd {
            Command::UpdateIOProgress { io_id, .. } => {
                self.nodes[i].core.engine.state.log_progress_mut().submit(io_id.clone());
                self.nodes[i].noti.push_back(Notification::LocalIO { io_id });
            }
            Command::AppendEntries { committed_vote, entries } => {
                let last = entries.last().unwrap().log_id();
                let io_id = IOId::new_log_io(committed_vote, Some(last.clone()));
                self.nodes[i].core.engine.state.log_progress_mut().submit(io_id.clone());
                let n = &mut self.nodes[i];
                let written: Vec<Entry> = entries.iter().cloned().collect();
                for e in entries.into_iter() {
                    let base = match &n.purged {
                        None => 0,
                        Some(p) => p.index + 1,
                    };
                    let at = (e.log_id().index - base) as usize;
                    assert!(at <= n.log.len(), "append leaves a hole");
                    n.log.truncate(at);
                    n.log.push(e);
                }
                n.io.push_back(Io::Log(io_id, written));
            }
            Command::SaveVote { vote } => {
                let io_id = IOId::new(&vote);
                self.nodes[i].core.engine.state.log_progress_mut().submit(io_id.clone());
                self.nodes[i].vote = Some(vote.clone());
                self.nodes[i].noti.push_back(Notification::LocalIO { io_id });
                {
                    if let Some(cand) = pending_vote(&vote) {
                        self.nodes[i].noti.push_back(Notification::VoteResponse {
                            target: id,
                            resp: VoteResponse::new(&vote, None, true),
                            candidate_vote: cand,
                        });
                    }
                }
            }
            Command::PurgeLog { upto } => {
                let n = &mut self.nodes[i];
                while let Some(e) = n.log.first() {
                    if e.log_id().index <= upto.index {
                        n.log.remove(0);
                    } else {
                        break;
                    }
                }
                n.durable.retain(|e| e.log_id().index > upto.index);
                n.purged = Some(upto.clone());
                // [O8-4] `run_purge_log`: a responder below the purge learns its entry is discarded
                for (_, tx) in drain_responders_upto(&mut self.nodes[i].core, upto.index) {
                    let res = write_discarded(&self.nodes[i].core);
                    responder_complete(tx, res);
                }
                update_purged(&mut self.nodes[i].core, upto);
            }
            Command::TruncateLog { after } => {
                let n = &mut self.nodes[i];
                let keep = match &after {
                    None => 0,
                    Some(a) => {
                        let base = match &n.purged {
                            None => 0,
                            Some(p) => p.index + 1,
                        };
                        (a.index + 1 - base) as usize
                    }
                };
                n.log.truncate(keep);
                n.durable.truncate(keep);
                // [O8-4] `run_truncate_log`: the responders of the cut entries learn they are discarded
                let from = match &after {
                    None => 0,
                    Some(a) => a.index + 1,
                };
                for (_, tx) in drain_responders_from(&mut self.nodes[i].core, from) {
                    let res = write_discarded(&self.nodes[i].core);
                    responder_complete(tx, res);
                }
            }
            Command::SendVote { vote_req } => self.send_vote(i, vote_req, false),
            Command::SendPreVote { vote_req } => self.send_vote(i, vote_req, true),
            Command::ReplicateCommitted { committed } => {
                let n = &mut self.nodes[i];
                if committed > n.bcast_committed {
                    n.bcast_committed = committed;
                    for s in n.streams.values_mut() {
                        if s.payload.is_none() {
                            let m = s.remote_matched.clone();
                            s.inflight_id = None;
                            s.payload = Some(Payload::Probe { log_id_range: LogIdRange::new(m.clone(), m) });
                        }
                    }
                }
            }
            Command::BroadcastHeartbeat { session_id, bypass_min_interval } => {
                self.broadcast_heartbeat(i, session_id, bypass_min_interval)
            }
            Command::SaveCommittedAndApply { already_applied, upto } => {
                self.nodes[i].core.engine.state.apply_progress_mut().submit(upto.clone());
                self.nodes[i].committed = Some(upto.clone());
                let first_index = match &already_applied {
                    None => 0,
                    Some(a) => a.index + 1,
                };
                let first = self.nodes[i].core.engine.state.get_log_id(first_index).unwrap();
                // [O8-4] `apply_to_state_machine`: the responders up to `upto` learn their commit and ride with the apply
                let mut rs = drain_responders_upto(&mut self.nodes[i].core, upto.index);
                for (idx, tx) in rs.iter_mut() {
                    let lid = self.nodes[i].core.engine.state.get_log_id(*idx).unwrap();
                    responder_commit(tx, lid);
                }
                self.nodes[i].sm.push_back(SmJob::Apply(first, upto, rs));
            }
            Command::Replicate { target, req } => {
                if let Some(s) = self.nodes[i].streams.get_mut(&target) {
                    s.inflight_id = Some(req.inflight_id);
                    s.payload = Some(req.payload);
                }
            }
            Command::ReplicateSnapshot { target, inflight_id, .. } => {
                if let Some(s) = self.nodes[i].streams.get_mut(&target) {
                    s.snap = Some(inflight_id);
                }
            }
            Command::BroadcastTransferLeader { req } => {
                for to in effective_voters(&self.nodes[i].core) {
                    if to != id {
                        self.net.push(Msg::Transfer { from: id, to, req: req.clone() });
                    }
                }
            }
            Command::CloseReplicationStreams => {
                self.nodes[i].streams.clear();
            }
            Command::FailPendingReads => fail_pending_reads(&mut self.nodes[i].core),
            Command::RebuildReplicationStreams { leader_vote, targets, close_old_streams } => {
                let n = &mut self.nodes[i];
                let mut old = std::mem::take(&mut n.streams);
                for t in targets.iter() {
                    let kept = if close_old_streams { None } else { old.remove(&t.target) };
                    let s = match kept {
                        Some(s) => s,
                        None => Stream {
                            stream_id: t.progress.data.stream_id,
                            leader_vote: leader_vote.clone(),
                            payload: None,
                            inflight_id: None,
                            remote_matched: t.progress.matching.clone(),
                            snap: None,
                        },
                    };
                    n.streams.insert(t.target, s);
                }
            }
            Command::StateMachine { command } => {
                sm_submit(&mut self.nodes[i].core, &command);
                let job = match command {
                    sm::Command::BuildSnapshot => SmJob::Build,
                    sm::Command::InstallFullSnapshot { log_io_id, snapshot } => SmJob::Install(log_io_id, snapshot.meta),
                    other => panic!("state-machine command outside the scenarios: {:?}", other),
                };
                self.nodes[i].sm.push_back(job);
            }
            Command::Respond { resp, .. } => resp.send(),
        }
    }

    fn send_vote(&mut self, i: usize, req: VReq, pre: bool) {
        let id = self.nodes[i].id;
        for to in effective_voters(&self.nodes[i].core) {
            if to != id {
                self.net.push(Msg::VoteReq { from: id, to, req: req.clone(), pre });
            }
        }
    }

    /// `RaftCore::broadcast_heartbeat` with the heartbeat workers' requests.
    fn broadcast_heartbeat(&mut self, i: usize, session_id: SessionId, bypass: bool) {
        let id = self.nodes[i].id;
        let Some(cur) = session_id_of(&self.nodes[i].core) else { return };
        if cur != session_id {
            return;
        }
        let committed = self.nodes[i].core.engine.state.cluster_committed().cloned();
        let now = now();
        let min_interval = Duration::from_millis(heartbeat_min_interval(&self.nodes[i].core));
        let vote = leader_vote(&self.nodes[i].core).unwrap();
        for (t, matching, stream_id) in leader_targets(&self.nodes[i].core) {
            if t == id {
                continue;
            }
            if !(bypass || leader_need_heartbeat(&self.nodes[i].core, t, now, min_interval)) {
                continue;
            }
            let req = AppendEntriesRequest {
                vote: vote.clone().into_vote(),
                prev_log_id: matching.clone(),
                leader_commit: committed.clone(),
                entries: vec![],
            };
            self.net.push(Msg::AeReq { from: id, to: t, req, ctx: AeCtx::Heartbeat { stream_id, time: now, matching } });
        }
    }

    /// One AppendEntries request from a stream (`StreamState::next_request`).
    fn pump_stream(&mut self, i: usize, target: u64) {
        let id = self.nodes[i].id;
        let max = self.k.max_entries;
        let last_local = Self::last_log_id(&self.nodes[i]);
        let committed = self.nodes[i].bcast_committed.clone();
        if let Some(inflight_id) = self.nodes[i].streams.get(&target).and_then(|s| s.snap) {
            // the snapshot transmitter: the current snapshot, sent whole
            let Some((meta, entries)) = self.nodes[i].snapshot.clone() else { return };
            let s = self.nodes[i].streams.get_mut(&target).unwrap();
            s.snap = None;
            let vote = s.leader_vote.clone().into_vote();
            let stream_id = s.stream_id;
            self.net.push(Msg::Snap { from: id, to: target, vote, meta, entries, stream_id, inflight_id, time: now() });
            return;
        }
        let n = &self.nodes[i];
        let Some(s) = n.streams.get(&target) else { return };
        let Some(payload) = s.payload.clone() else { return };
        let (prev, last) = match &payload {
            Payload::Probe { log_id_range } => (log_id_range.prev.clone(), log_id_range.last.clone()),
            Payload::LogsSince { prev } => {
                if *prev >= last_local {
                    return;
                }
                (prev.clone(), last_local.clone())
            }
        };
        let start = match &prev {
            None => 0,
            Some(p) => p.index + 1,
        };
        let end = match &last {
            None => 0,
            Some(l) => l.index + 1,
        };
        let mut entries = vec![];
        let mut idx = start;
        while idx < end && (entries.len() as u64) < max {
            match Self::node_entry(n, idx) {
                Some(e) => entries.push(e),
                None => break,
            }
            idx += 1;
        }
        let sent_last = match entries.last() {
            Some(e) => Some(e.log_id()),
            None => prev.clone(),
        };
        let req = AppendEntriesRequest {
            vote: s.leader_vote.clone().into_vote(),
            prev_log_id: prev.clone(),
            leader_commit: committed,
            entries,
        };
        let ctx = AeCtx::Stream { stream_id: s.stream_id, inflight_id: s.inflight_id, time: now() };
        let s = self.nodes[i].streams.get_mut(&target).unwrap();
        // `StreamState::update_sent`: the payload's own completion rule (verified code in the port)
        s.payload = payload.update_sent(sent_last);
        self.net.push(Msg::AeReq { from: id, to: target, req, ctx });
    }

    // ---- replies ----

    fn poll_waits(&mut self) {
        let mut k = 0;
        while k < self.waits.len() {
            if let Wait::Write { node, wid, rx } = &mut self.waits[k] {
                let (node, wid) = (*node, *wid);
                match try_recv(rx) {
                    Some(r) => {
                        let line = format!("  membership #{} at n{}: {}", wid, node, write_res_str(&r));
                        self.stat(if r.is_ok() { "mem.ok" } else { "mem.err" });
                        self.waits.remove(k);
                        self.log(line);
                    }
                    None => k += 1,
                }
                continue;
            }
            if let Wait::Read { node, rid, rx } = &mut self.waits[k] {
                let (node, rid) = (*node, *rid);
                match try_recv(rx) {
                    Some(r) => {
                        let line = format!("  read #{} at n{}: {}", rid, node, read_res_str(&r));
                        self.stat(if r.is_ok() { "read.ok" } else { "read.err" });
                        self.waits.remove(k);
                        self.log(line);
                    }
                    None => k += 1,
                }
                continue;
            }
            let got = match &mut self.waits[k] {
                Wait::Vote { node, to, rx, cand, pre } => {
                    try_recv(rx).map(|resp| Msg::VoteResp { from: *node, to: *to, resp, cand: cand.clone(), pre: *pre })
                }
                Wait::Ae { node, to, rx, ctx } => {
                    try_recv(rx).map(|res| Msg::AeResp { from: *node, to: *to, res, ctx: ctx.clone() })
                }
                Wait::Snap { node, to, rx, sender_vote, meta, stream_id, inflight_id, time } => try_recv(rx).map(|resp| Msg::SnapResp {
                    from: *node,
                    to: *to,
                    resp,
                    sender_vote: sender_vote.clone(),
                    meta: meta.clone(),
                    stream_id: *stream_id,
                    inflight_id: *inflight_id,
                    time: *time,
                }),
                Wait::Read { .. } | Wait::Write { .. } => unreachable!(),
            };
            match got {
                Some(m) => {
                    self.waits.remove(k);
                    self.net.push(m);
                }
                None => k += 1,
            }
        }
    }

    fn idx(&self, id: u64) -> usize {
        self.nodes.iter().position(|n| n.id == id).unwrap()
    }

    fn deliver(&mut self, m: Msg) {
        match m {
            Msg::VoteReq { from, to, req, pre } => {
                self.log(format!("deliver vote_req{} {}->{}: {}", if pre { "(pre)" } else { "" }, from, to, req));
                let i = self.idx(to);
                let (tx, rx) = oneshot();
                pt(|| core_vote_req(&mut self.nodes[i].core, req.clone(), tx, pre));
                let cand = to_non_committed(&req.vote);
                self.waits.push(Wait::Vote { node: to, to: from, rx, cand, pre });
                self.run_commands(i);
            }
            Msg::VoteResp { from, to, resp, cand, pre } => {
                self.log(format!("deliver vote_resp{} {}->{}: {}", if pre { "(pre)" } else { "" }, from, to, resp));
                let i = self.idx(to);
                let n = if pre {
                    Notification::PreVoteResponse { target: from, resp, candidate_vote: cand }
                } else {
                    Notification::VoteResponse { target: from, resp, candidate_vote: cand }
                };
                self.nodes[i].noti.push_back(n);
            }
            Msg::AeReq { from, to, req, ctx } => {
                self.log(format!("deliver ae_req {}->{}: {}", from, to, req));
                let i = self.idx(to);
                let (tx, rx) = oneshot();
                pt(|| core_ae(&mut self.nodes[i].core, req, tx));
                self.waits.push(Wait::Ae { node: to, to: from, rx, ctx });
                self.run_commands(i);
            }
            Msg::Snap { from, to, vote, meta, entries, stream_id, inflight_id, time } => {
                self.log(format!("deliver snapshot {}->{}: vote {}, {}", from, to, vote, snap_meta_str(&meta)));
                self.snap_data.insert(snap_meta_str(&meta), entries);
                let i = self.idx(to);
                let (tx, rx) = oneshot();
                pt(|| core_install_snapshot(&mut self.nodes[i].core, vote.clone(), meta.clone(), tx));
                self.waits.push(Wait::Snap { node: to, to: from, rx, sender_vote: vote, meta, stream_id, inflight_id, time });
                self.run_commands(i);
            }
            Msg::SnapResp { from, to, resp, sender_vote, meta, stream_id, inflight_id, time } => {
                self.log(format!("deliver snapshot_resp {}->{}: {}", from, to, resp.vote));
                let i = self.idx(to);
                let Some(s) = self.nodes[i].streams.get(&from) else { return };
                if s.stream_id != stream_id {
                    return;
                }
                let leader_vote = s.leader_vote.clone();
                if vote_gt(&resp.vote, &sender_vote) {
                    self.nodes[i].noti.push_back(Notification::HigherVote { target: from, higher: resp.vote, leader_vote });
                } else {
                    self.nodes[i].noti.push_back(Notification::HeartbeatProgress { stream_id, sending_time: time, target: from });
                    self.nodes[i].noti.push_back(Notification::ReplicationProgress {
                        stream_id,
                        progress: Progress { target: from, result: Ok(rep_result(Ok(meta.last_log_id.clone()))) },
                        inflight_id: Some(inflight_id),
                    });
                }
            }
            Msg::Transfer { from, to, req } => {
                let i = self.idx(to);
                let r = pt(|| core_handle_transfer_leader(&mut self.nodes[i].core, &req));
                self.log(format!("deliver transfer_leader {}->{}: {}: {}", from, to, req, r));
                self.run_commands(i);
            }
            Msg::AeResp { from, to, res, ctx } => {
                self.log(format!("deliver ae_resp {}->{}: {}", from, to, res_str(&res)));
                let i = self.idx(to);
                self.on_ae_resp(i, from, res, ctx);
            }
        }
    }

    /// The replication stream / heartbeat worker receiving a reply (`handle_response_stream`,
    /// `HeartbeatWorker::handle_stream_result`).
    fn on_ae_resp(&mut self, i: usize, target: u64, res: AeRes, ctx: AeCtx) {
        match ctx {
            AeCtx::Stream { stream_id, inflight_id, time } => {
                let Some(s) = self.nodes[i].streams.get_mut(&target) else { return };
                if s.stream_id != stream_id {
                    return;
                }
                let leader_vote = s.leader_vote.clone();
                match res {
                    Ok(matching) => {
                        s.remote_matched = matching.clone();
                        let mut ns = vec![Notification::HeartbeatProgress { stream_id, sending_time: time, target }];
                        if !(matching.is_none() && inflight_id.is_none()) {
                            ns.push(Notification::ReplicationProgress {
                                stream_id,
                                progress: Progress { target, result: Ok(rep_result(Ok(matching))) },
                                inflight_id,
                            });
                        }
                        self.nodes[i].noti.extend(ns);
                    }
                    Err(StreamAppendError::Conflict(c)) => {
                        s.payload = None;
                        self.nodes[i].noti.push_back(Notification::HeartbeatProgress { stream_id, sending_time: time, target });
                        self.nodes[i].noti.push_back(Notification::ReplicationProgress {
                            stream_id,
                            progress: Progress { target, result: Ok(rep_result(Err(c))) },
                            inflight_id,
                        });
                    }
                    Err(StreamAppendError::HigherVote(v)) => {
                        s.payload = None;
                        self.nodes[i].noti.push_back(Notification::HigherVote { target, higher: v, leader_vote });
                    }
                }
            }
            AeCtx::Heartbeat { stream_id, time, matching } => {
                let Some(leader_vote) = leader_vote(&self.nodes[i].core) else { return };
                match res {
                    Ok(_) => self.nodes[i].noti.push_back(Notification::HeartbeatProgress { stream_id, sending_time: time, target }),
                    Err(StreamAppendError::Conflict(_)) => {
                        self.nodes[i].noti.push_back(Notification::ReplicationProgress {
                            stream_id,
                            progress: Progress { target, result: Ok(rep_result(Err(matching.unwrap()))) },
                            inflight_id: None,
                        });
                        self.nodes[i].noti.push_back(Notification::HeartbeatProgress { stream_id, sending_time: time, target });
                    }
                    Err(StreamAppendError::HigherVote(v)) => {
                        self.nodes[i].noti.push_back(Notification::HigherVote { target, higher: v, leader_vote })
                    }
                }
            }
        }
    }

    // ---- the event loop ----

    fn state_lines(&mut self) {
        for k in 0..self.nodes.len() {
            let l = format!("  n{} {}", self.nodes[k].id, state_line(&self.nodes[k].core));
            self.log(l);
        }
    }

    /// A node crashes and restarts at once, from its durable store (`RaftCore` rebuilt by `Raft::new`:
    /// `get_initial_state`, `Engine::new`, `startup`). Only a node whose log writes are all flushed
    /// crashes (no entry is lost: the lossy case is outside the storage contract the port assumes).
    fn crash_restart(&mut self) {
        let Some(i) = self.pick(|nd| nd.io.is_empty()) else { return };
        let id = self.nodes[i].id;
        let nd = &mut self.nodes[i];
        assert!(nd.durable.len() == nd.log.len());
        // `get_initial_state`: the state machine is volatile; the snapshot is installed, then the stored
        // committed entries are re-applied, so `last_applied` = max(snapshot, committed)
        let snap_meta = nd.snapshot.as_ref().map(|(m, _)| m.clone());
        let snap_entries: Vec<Entry> = nd.snapshot.as_ref().map(|(_, e)| e.clone()).unwrap_or_default();
        let snap_last = snap_entries.last().map(|e| e.log_id());
        let applied = std::cmp::max(snap_last.clone(), nd.committed.clone());
        let aidx = applied.as_ref().map(|a| a.index);
        let mut history = snap_entries.clone();
        for e in nd.durable.iter() {
            if snap_last.as_ref().is_none_or(|l| e.log_id().index > l.index) {
                history.push(e.clone());
            }
        }
        // a hole between the log and `last_applied` is purged away
        let last_log = match nd.durable.last() {
            Some(e) => Some(e.log_id()),
            None => nd.purged.clone(),
        };
        if last_log < applied {
            nd.durable.clear();
            nd.log.clear();
            nd.purged = applied.clone();
        }
        let mut keys = vec![];
        for k in 0..nd.durable.len() {
            let last = k + 1 == nd.durable.len();
            if last || nd.durable[k + 1].log_id().leader_id != nd.durable[k].log_id().leader_id {
                keys.push(nd.durable[k].log_id());
            }
        }
        let below: Vec<Entry> = history.iter().filter(|e| aidx.is_some_and(|a| e.log_id().index <= a)).cloned().collect();
        let mem_sm = last_membership(&below);
        let mut mem_log: Vec<(Option<LogId>, Option<Membership0>)> = vec![];
        for e in nd.durable.iter() {
            if let EntryPayload::Membership(m) = &e.payload {
                if aidx.is_none_or(|a| e.log_id().index > a) {
                    mem_log.push((Some(e.log_id()), Some(m.clone())));
                }
            }
        }
        let (mc, me) = match mem_log.len() {
            0 => (mem_sm.clone(), mem_sm),
            1 => (mem_sm, mem_log[0].clone()),
            k => (mem_log[k - 2].clone(), mem_log[k - 1].clone()),
        };
        nd.applied = below;
        nd.sm.clear();
        nd.noti.clear();
        nd.streams.clear();
        nd.bcast_committed = None;
        let st = restart_state(id, nd.vote.clone(), keys, mc, me, applied, nd.purged.clone(), snap_meta);
        let et = 150 + 37 * id;
        let config = nd.core.config.clone();
        nd.core = new_core(id, config, st, et);
        self.waits.retain(|w| match w {
            Wait::Vote { node, .. } | Wait::Ae { node, .. } | Wait::Read { node, .. } | Wait::Write { node, .. } | Wait::Snap { node, .. } => *node != id,
        });
        self.log(format!("crash+restart n{}", id));
        self.stat("crash");
        core_startup(&mut self.nodes[i].core);
        self.run_commands(i);
    }

    /// A lost message seen by its replication stream: an AppendEntries RPC that fails (request or reply
    /// lost) is reported to the core as an error (`send_progress_error`, only with an inflight id); a lost
    /// snapshot transfer is retried by the transmitter.
    fn lost(&mut self, m: Msg) {
        let (leader, target, stream_id, inflight_id) = match m {
            Msg::AeReq { from, to, ctx: AeCtx::Stream { stream_id, inflight_id, .. }, .. } => (from, to, stream_id, inflight_id),
            Msg::AeResp { from, to, ctx: AeCtx::Stream { stream_id, inflight_id, .. }, .. } => (to, from, stream_id, inflight_id),
            Msg::Snap { from, to, stream_id, inflight_id, .. } | Msg::SnapResp { to: from, from: to, stream_id, inflight_id, .. } => {
                let i = self.idx(from);
                if let Some(s) = self.nodes[i].streams.get_mut(&to) {
                    if s.stream_id == stream_id {
                        s.snap = Some(inflight_id);
                    }
                }
                return;
            }
            _ => return,
        };
        let Some(inflight_id) = inflight_id else { return };
        let i = self.idx(leader);
        let Some(s) = self.nodes[i].streams.get(&target) else { return };
        if s.stream_id != stream_id {
            return;
        }
        self.nodes[i].noti.push_back(Notification::ReplicationProgress {
            stream_id,
            progress: Progress { target, result: Err(String::from("RPC lost")) },
            inflight_id: Some(inflight_id),
        });
    }

    fn stat(&mut self, k: &str) {
        *self.stats.entry(String::from(k)).or_insert(0) += 1;
    }

    /// A random node among those `ok` accepts.
    fn pick(&mut self, ok: impl Fn(&Node) -> bool) -> Option<usize> {
        let c: Vec<usize> = (0..self.nodes.len()).filter(|&i| ok(&self.nodes[i])).collect();
        if c.is_empty() {
            return None;
        }
        Some(c[self.rng.below(c.len() as u64) as usize])
    }

    fn step(&mut self, step: u64) {
        let n = self.nodes.len() as u64;
        let r = self.rng.below(100);
        self.log(format!("step {} r={}", step, r));
        if r < 12 {
            // time passes; a node's tick fires
            self.now_us += self.rng.below(self.k.tick_ms * 1000) + 1;
            vclock_set_us(self.now_us);
            let i = self.rng.below(n) as usize;
            self.ticks += 1;
            let t = self.ticks;
            self.log(format!("tick n{} t={}us", self.nodes[i].id, self.now_us));
            pt(|| core_notify(&mut self.nodes[i].core, Notification::Tick { i: t }));
            self.run_commands(i);
            if read_deadline_due(&self.nodes[i].core) {
                self.nodes[i].noti.push_back(Notification::PendingReadDeadlineReached);
            }
        } else if r < 47 {
            if self.net.is_empty() {
                return;
            }
            let k = self.rng.below(self.net.len() as u64) as usize;
            let m = self.net.remove(k);
            let (from, to) = match &m {
                Msg::VoteReq { from, to, .. } | Msg::VoteResp { from, to, .. } | Msg::AeReq { from, to, .. } | Msg::AeResp { from, to, .. } | Msg::Transfer { from, to, .. } | Msg::Snap { from, to, .. } | Msg::SnapResp { from, to, .. } => (*from, *to),
            };
            if self.cut[self.idx(from)] || self.cut[self.idx(to)] {
                self.log(format!("cut {}->{}", from, to));
                self.stat("net.cut");
                self.lost(m);
                return;
            }
            if self.rng.chance(self.k.drop_pct) {
                self.log(String::from("drop a message"));
                self.stat("net.drop");
                self.lost(m);
                return;
            }
            self.deliver(m);
        } else if r < 67 {
            let Some(i) = self.pick(|nd| !nd.noti.is_empty()) else { return };
            let nt = self.nodes[i].noti.pop_front().unwrap();
            self.log(format!("notify n{}: {}", self.nodes[i].id, noti_str(&nt)));
            pt(|| core_notify(&mut self.nodes[i].core, nt));
            self.run_commands(i);
        } else if r < 76 {
            let Some(i) = self.pick(|nd| !nd.io.is_empty()) else { return };
            let Io::Log(io_id, written) = self.nodes[i].io.pop_front().unwrap();
            self.log(format!("flush n{}: {}", self.nodes[i].id, io_id));
            let nd = &mut self.nodes[i];
            let base = match &nd.purged {
                None => 0,
                Some(p) => p.index + 1,
            };
            for e in written {
                if e.log_id().index < base {
                    continue;
                }
                let at = (e.log_id().index - base) as usize;
                if at <= nd.durable.len() {
                    nd.durable.truncate(at);
                    nd.durable.push(e);
                }
            }
            self.nodes[i].noti.push_back(Notification::LocalIO { io_id });
        } else if r < 82 {
            let Some(i) = self.pick(|nd| !nd.sm.is_empty()) else { return };
            match self.nodes[i].sm.pop_front().unwrap() {
                SmJob::Apply(first, last, rs) => {
                    self.log(format!("apply n{}: {}..={}", self.nodes[i].id, first, last));
                    for idx in first.index..=last.index {
                        let e = Self::node_entry(&self.nodes[i], idx).expect("an applied entry is in the log");
                        self.nodes[i].applied.push(e);
                    }
                    // [O8-4] the state machine completes each entry's responder (`sm::Worker::apply`)
                    for (idx, tx) in rs {
                        let e = Self::node_entry(&self.nodes[i], idx).expect("a responded entry is in the log");
                        responder_complete(tx, write_ok(&e));
                    }
                    let nt = sm_apply_result(first.index, last.index + 1, last);
                    self.nodes[i].noti.push_back(nt);
                }
                SmJob::Build => {
                    let nd = &mut self.nodes[i];
                    let last = nd.applied.last().map(|e| e.log_id());
                    let meta = mk_snap_meta(last, last_membership(&nd.applied));
                    nd.snapshot = Some((meta.clone(), nd.applied.clone()));
                    let line = format!("build snapshot n{}: {}", nd.id, snap_meta_str(&meta));
                    nd.noti.push_back(sm_build_done(Some(meta)));
                    self.log(line);
                    self.stat("snapshot.build");
                }
                SmJob::Install(log_io_id, meta) => {
                    let entries = self.snap_data.get(&format!("{}", snap_meta_str(&meta))).cloned().expect("installed snapshot data");
                    let nd = &mut self.nodes[i];
                    nd.applied = entries.clone();
                    nd.snapshot = Some((meta.clone(), entries));
                    let line = format!("install snapshot n{}: {}", nd.id, snap_meta_str(&meta));
                    nd.noti.push_back(sm_install_done(log_io_id, meta));
                    self.log(line);
                    self.stat("snapshot.install");
                }
            }
        } else if r == 92 {
            if !self.rng.chance(self.k.ext_pct) {
                return;
            }
            let i = self.rng.below(n) as usize;
            let which = self.rng.below(4);
            let arg = self.rng.below(n);
            let r = pt(|| core_external(&mut self.nodes[i].core, which, arg));
            self.log(format!("external n{}: {}", self.nodes[i].id, r));
            self.stat(&format!("ext.{}", which));
            self.run_commands(i);
        } else if r < 93 {
            let Some(i) = self.pick(|nd| nd.streams.values().any(|s| s.payload.is_some() || s.snap.is_some())) else { return };
            let targets: Vec<u64> = self.nodes[i].streams.iter().filter(|(_, s)| s.payload.is_some() || s.snap.is_some()).map(|(t, _)| *t).collect();
            let t = targets[self.rng.below(targets.len() as u64) as usize];
            self.pump_stream(i, t);
        } else if r == 93 {
            if self.rng.chance(self.k.crash_pct) {
                self.crash_restart();
            }
        } else if r == 94 {
            if !self.rng.chance(self.k.snap_pct) {
                return;
            }
            let i = self.rng.below(n) as usize;
            let ok = pt(|| core_trigger_snapshot(&mut self.nodes[i].core));
            self.log(format!("trigger snapshot n{}: {}", self.nodes[i].id, ok));
            self.stat("snapshot.trigger");
            self.run_commands(i);
        } else if r < 98 {
            if self.rng.chance(self.k.read_pct) {
                let lead = self.pick(|nd| is_leader(&nd.core));
                let i = match lead {
                    Some(i) if self.rng.chance(80) => i,
                    _ => self.rng.below(n) as usize,
                };
                self.next_read += 1;
                let rid = self.next_read;
                let kind = self.rng.below(3);
                self.log(format!("read #{} at n{} kind={}", rid, self.nodes[i].id, kind));
                self.stat("read");
                let rx = pt(|| core_read(&mut self.nodes[i].core, kind));
                let id = self.nodes[i].id;
                self.waits.push(Wait::Read { node: id, rid, rx });
                self.run_commands(i);
                return;
            }
            if self.k.mem_pct > 0 && self.rng.chance(self.k.mem_pct) {
                // [O8-4] a membership request (`Raft::change_membership`'s step, `add_learner`, `Raft::append_membership`),
                // mostly at the leader; its completion is awaited
                let lead = self.pick(|nd| is_leader(&nd.core));
                let i = match lead {
                    Some(i) if self.rng.chance(80) => i,
                    _ => self.rng.below(n) as usize,
                };
                let kind = self.rng.below(6);
                let a = self.rng.below(n);
                let b = self.rng.below(n);
                let retain = self.rng.chance(50);
                self.next_mem += 1;
                let wid = self.next_mem;
                let (desc, rx) = pt(|| core_membership(&mut self.nodes[i].core, kind, a, b, retain));
                self.log(format!("membership #{} at n{}: {}", wid, self.nodes[i].id, desc));
                self.stat(&format!("mem.{}", kind));
                let id = self.nodes[i].id;
                self.waits.push(Wait::Write { node: id, wid, rx });
                self.run_commands(i);
                return;
            }
            if !self.rng.chance(self.k.write_pct * 4) {
                return;
            }
            // clients mostly find the leader
            let lead = self.pick(|nd| is_leader(&nd.core));
            let i = match lead {
                Some(i) if self.rng.chance(80) => i,
                _ => self.rng.below(n) as usize,
            };
            self.next_val += 1;
            let v = self.next_val;
            let ok = pt(|| core_write(&mut self.nodes[i].core, vec![EntryPayload::Normal(v)]));
            self.log(format!("write n{} v={} accepted={}", self.nodes[i].id, v, ok));
            self.stat(if ok { "write.accepted" } else { "write.refused" });
            self.run_commands(i);
        } else {
            // a partition: heal a cut node, or cut one off (the leader half of the time; a minority
            // stays cut at most). Cuts last hundreds of steps, longer than an election timeout.
            let cut_now = self.cut.iter().filter(|c| **c).count() as u64;
            if cut_now > 0 && self.rng.chance(20) {
                let Some(i) = self.pick(|nd| true) else { return };
                if self.cut[i] {
                    self.cut[i] = false;
                    self.log(format!("heal n{}", self.nodes[i].id));
                    self.stat("partition.heal");
                }
            } else if (cut_now + 1) * 2 < n && self.rng.chance(self.k.cut_pct) {
                let lead = self.pick(|nd| is_leader(&nd.core));
                let i = match lead {
                    Some(i) if self.rng.chance(50) => i,
                    _ => self.rng.below(n) as usize,
                };
                if !self.cut[i] {
                    self.cut[i] = true;
                    self.log(format!("cut n{}", self.nodes[i].id));
                    self.stat("partition.cut");
                }
            }
        }
    }
}

/// A notification as text, with its instant (wall-clock formatted by the host's display shim, which the
/// port replaced) as microseconds of the virtual clock.
fn noti_str(n: &Noti) -> String {
    match n {
        Notification::HeartbeatProgress { stream_id, sending_time, target } => {
            format!("HeartbeatProgress: target={}, stream_id: {}, sending_time: {}us", target, stream_id, instant_us(sending_time))
        }
        _ => format!("{}", n),
    }
}

fn res_str(r: &AeRes) -> String {
    match r {
        Ok(m) => match m {
            Some(m) => format!("Ok({})", m),
            None => String::from("Ok(None)"),
        },
        Err(e) => format!("Err({})", e),
    }
}

/// The last membership config among `entries`, with its log id (`get_membership` / the snapshot's
/// `last_membership`).
fn last_membership(entries: &[Entry]) -> (Option<LogId>, Option<Membership0>) {
    let mut r = (None, None);
    for e in entries {
        if let EntryPayload::Membership(m) = &e.payload {
            r = (Some(e.log_id()), Some(m.clone()));
        }
    }
    r
}

fn env_u64(k: &str, d: u64) -> u64 {
    std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(d)
}

pub(crate) fn main() {
    let n = env_u64("DIFF_N", 3);
    let cfg = env_u64("DIFF_CFG", 0);
    let seed = env_u64("DIFF_SEED", 1);
    let steps = env_u64("DIFF_STEPS", 2000);
    let k = knobs(cfg);
    vclock_set_us(0);
    let config = make_config(k.max_entries, k.pre_vote, k.keep);
    let mut nodes = vec![];
    for id in 0..n {
        let st = fresh_state(id);
        let core = new_core(id, config.clone(), st, 150 + 37 * id);
        nodes.push(Node {
            id,
            core,
            log: vec![],
            purged: None,
            vote: None,
            committed: None,
            durable: vec![],
            io: VecDeque::new(),
            sm: VecDeque::new(),
            snapshot: None,
            applied: vec![],
            noti: VecDeque::new(),
            streams: BTreeMap::new(),
            bcast_committed: None,
        });
    }
    let mut sim = Sim {
        rng: Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1),
        k,
        nodes,
        net: vec![],
        waits: vec![],
        now_us: 0,
        ticks: 0,
        next_val: 0,
        next_read: 0,
        next_mem: 0,
        cut: vec![false; n as usize],
        stats: BTreeMap::new(),
        snap_data: BTreeMap::new(),
        quiet: env_u64("DIFF_BENCH", 0) == 1,
        out: String::new(),
    };
    sim.log(config_line(&config));
    for i in 0..n as usize {
        core_startup(&mut sim.nodes[i].core);
        sim.run_commands(i);
    }
    // [O8-4] in the membership scenarios the last node starts outside the membership and is added by a change
    let voters = if k.last_outside && n > 1 { (0..n - 1).collect() } else { (0..n).collect() };
    let ok = core_initialize(&mut sim.nodes[0].core, voters);
    sim.log(format!("initialize n0: {}", ok));
    sim.run_commands(0);
    let micro = env_u64("DIFF_MICRO", 0);
    if micro > 0 {
        // openraft's own `leader_append_entries` benchmark (benches/bench/leader_append_entries.rs) at
        // the boundary `RaftCore` calls: `write_entries` on an established leader, the emitted commands
        // dropped (`clear_commands`). The cluster first runs until a leader accepts writes.
        sim.quiet = true;
        let mut s = 0;
        let lead = loop {
            sim.step(s);
            s += 1;
            if sim.stats.get("write.accepted").cloned().unwrap_or(0) > 0 {
                if let Some(i) = sim.pick(|nd| is_leader(&nd.core)) {
                    break i;
                }
            }
            assert!(s < 100_000, "no leader");
        };
        PT_NS.with(|c| c.set(0));
        let batch = env_u64("DIFF_BATCH", 1);
        let t0 = std::time::Instant::now();
        for k in 0..micro {
            let payloads: Vec<_> = (0..batch).map(|j| EntryPayload::Normal(k * batch + j)).collect();
            assert!(pt(|| core_write(&mut sim.nodes[lead].core, payloads)));
            while pt(|| sim.nodes[lead].core.engine.output.pop_command()).is_some() {}
        }
        let total = t0.elapsed().as_nanos();
        let p = PT_NS.with(|c| c.get());
        println!("micro side={} op=leader_append batch={} iters={} protocol_ns={} total_ns={} ns_per_op={}", SIDE, batch, micro, p, total, p / micro as u128);
        return;
    }
    let t_all = std::time::Instant::now();
    PT_NS.with(|c| c.set(0));
    for s in 0..steps {
        sim.step(s);
        if !sim.quiet {
            sim.state_lines();
        }
    }
    if sim.quiet {
        let total = t_all.elapsed().as_nanos();
        let p = PT_NS.with(|c| c.get());
        let wa = sim.stats.get("write.accepted").cloned().unwrap_or(0);
        println!("bench side={} n={} cfg={} seed={} steps={} protocol_ns={} total_ns={} writes={}", SIDE, n, cfg, seed, steps, p, total, wa);
        return;
    }
    // the applied sequences agree (a prefix of one another)
    let mut longest: Vec<String> = vec![];
    for nd in sim.nodes.iter() {
        let a: Vec<String> = nd.applied.iter().map(ent).collect();
        if a.len() > longest.len() {
            longest = a;
        }
    }
    let mut agree = true;
    for nd in sim.nodes.iter() {
        for (j, e) in nd.applied.iter().enumerate() {
            if ent(e) != longest[j] {
                agree = false;
            }
        }
    }
    let mut summary = String::new();
    let _ = write!(summary, "summary:");
    for nd in sim.nodes.iter() {
        let _ = write!(summary, " n{}(applied={},log={})", nd.id, nd.applied.len(), nd.log.len());
    }
    let _ = write!(summary, " agree={}", agree);
    sim.log(summary);
    let st: Vec<String> = sim.stats.iter().map(|(k, v)| format!("{}={}", k, v)).collect();
    sim.log(format!("stats: {}", st.join(" ")));
    print!("{}", sim.out);
}
