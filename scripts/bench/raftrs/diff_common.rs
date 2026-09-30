// Differential test (audit §6): the same deterministic scenario is driven
// against the original raft-rs and against the port; every message, Ready and
// periodic node state is printed field by field, and the two traces must be
// byte-identical. Compiled twice like bench_common.rs; only `super::prelude`
// differs.
use super::prelude::*;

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
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

fn fnv(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h ^= *b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// cfg 5 (A9): a configuration entry's payload, decoded (the two builds encode
/// it differently -- protobuf against the port's fixed layout -- so its bytes
/// are compared by content, not by hash).
fn cc_desc(e: &Entry) -> String {
    match e.get_entry_type() {
        EntryType::EntryConfChange => {
            let mut cc = ConfChange::default();
            match cc.merge_from_bytes(&e.data[..]) {
                Ok(()) => format!("cc[{:?}({})]", cc.change_type, cc.node_id),
                Err(_) => "cc[bad]".to_string(),
            }
        }
        EntryType::EntryConfChangeV2 => {
            let mut cc = ConfChangeV2::default();
            match cc.merge_from_bytes(&e.data[..]) {
                Ok(()) => {
                    let ch: Vec<String> = cc.changes.iter().map(|c| format!("{:?}({})", c.change_type, c.node_id)).collect();
                    format!("ccv2[{:?}:{}]", cc.transition, ch.join(","))
                }
                Err(_) => "ccv2[bad]".to_string(),
            }
        }
        _ => String::new(),
    }
}

fn ent_desc(e: &Entry) -> String {
    if e.get_entry_type() != EntryType::EntryNormal {
        format!("({},{},{:?},{})", e.index, e.term, e.get_entry_type(), cc_desc(e))
    } else {
        format!("({},{},{:?},{},{:x})", e.index, e.term, e.get_entry_type(), e.data.len(), fnv(&e.data[..]))
    }
}

fn msg_desc(m: &Message) -> String {
    let ents: Vec<String> = m.entries.iter().map(ent_desc).collect();
    format!(
        "{:?} {}->{} t={} i={} lt={} c={} ct={} rej={} hint={} rs={} snap={} ctx={:x} ents=[{}]",
        m.get_msg_type(), m.from, m.to, m.term, m.index, m.log_term, m.commit, m.commit_term,
        m.reject, m.reject_hint, m.request_snapshot, m.get_snapshot().get_metadata().index,
        fnv(&m.context[..]), ents.join(",")
    )
}

/// cfg 11 (A12): a Ready the host took through the split API but has not yet reported
/// persisted: its number, hard state and entries (what the durable copy of the store takes
/// when it is), and the messages that wait for that report (a follower's).
struct PendingReady {
    number: u64,
    hs: Option<HardState>,
    entries: Vec<Entry>,
    msgs: Vec<Message>,
}

struct Scenario {
    cfg_kind: u32,
    nodes: Vec<RawNode<MemStorage>>,
    isolated: Vec<bool>,
    iso_until: Vec<usize>,
    queue: Vec<Message>,
    out: Vec<String>,
    // cfg 11 (A12): per node, the Readies not yet reported persisted, and the durable copy of
    // its store (the hard state and entries of the Readies it did report: what a restart reads)
    pending: Vec<Vec<PendingReady>>,
    durable_hs: Vec<HardState>,
    durable_entries: Vec<Vec<Entry>>,
}

/// The configuration of node `id` under scenario `cfg_kind` (shared by the
/// start and, in cfg 10, by a restart).
fn node_config(id: u64, cfg_kind: u32) -> Config {
    let mut cfg = Config::new(id);
    cfg.election_tick = 10;
    cfg.heartbeat_tick = 3;
    // raft-rs's only randomness: the election timeout. Pin it, but
    // stagger it per node (a fixed common value splits every vote).
    cfg.min_election_tick = 10 + 2 * id as usize;
    cfg.max_election_tick = cfg.min_election_tick + 1;
    // cfg 6 (A9+): skip the commit broadcast, small in-flight windows (flow control
    // below adjusts and frees them at run time)
    if cfg_kind == 6 {
        cfg.skip_bcast_commit = true;
        cfg.max_size_per_msg = 1024;
        cfg.max_inflight_msgs = 2;
    }
    if cfg_kind == 1 || cfg_kind == 3 || cfg_kind == 4 {
        cfg.pre_vote = true;
        cfg.check_quorum = true;
        cfg.max_size_per_msg = 1024;
        cfg.max_inflight_msgs = 4;
    }
    cfg
}

impl Scenario {
    fn new(n: u64, cfg_kind: u32) -> Scenario {
        let voters: Vec<u64> = (1..=n).collect();
        let nodes = (1..=n)
            .map(|id| {
                let cs = ConfState::from((voters.clone(), vec![]));
                let storage = MemStorage::new_with_conf_state(cs);
                let cfg = node_config(id, cfg_kind);
                let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
                if cfg_kind == 2 {
                    // group commit (A7-3): voters 1,2 | 3,4 | 5 in three groups
                    node.raft.enable_group_commit(true);
                    let groups: Vec<(u64, u64)> = voters.iter().map(|&v| (v, (v + 1) / 2)).collect();
                    node.raft.assign_commit_groups(&groups);
                }
                node
            })
            .collect();
        let mut pending = Vec::new();
        let mut durable_entries = Vec::new();
        for _ in 0..n { pending.push(Vec::new()); durable_entries.push(Vec::new()); }
        Scenario { cfg_kind, nodes, isolated: vec![false; n as usize], iso_until: vec![0; n as usize], queue: Vec::new(), out: Vec::new(),
            pending, durable_hs: vec![HardState::default(); n as usize], durable_entries }
    }

    fn emit(&mut self, s: String) { self.out.push(s); }

    fn ready(&mut self, i: usize) {
        if !self.nodes[i].has_ready() {
            self.emit(format!("ready n{} none", i + 1));
            return;
        }
        let mut rd = self.nodes[i].ready();
        let hs_taken = rd.hs().cloned(); // cfg 11: what the durable copy takes when the Ready is reported persisted
        let mut line = format!("ready n{}", i + 1);
        if let Some(ss) = rd.ss() {
            line += &format!(" ss=({},{:?})", ss.leader_id, ss.raft_state);
        }
        if let Some(hs) = rd.hs() {
            line += &format!(" hs=({},{},{})", hs.term, hs.vote, hs.commit);
            let hs = hs.clone();
            log_mut(&mut self.nodes[i].raft).store.wl().set_hardstate(hs);
        }
        if !rd.snapshot().is_empty() {
            line += &format!(" snap={}", rd.snapshot().get_metadata().index);
            let snap = rd.snapshot().clone();
            log_mut(&mut self.nodes[i].raft).store.wl().apply_snapshot(snap).unwrap();
        }
        let ents = rd.take_entries();
        if !ents.is_empty() {
            let d: Vec<String> = ents.iter().map(ent_desc).collect();
            line += &format!(" ents=[{}]", d.join(","));
            log_mut(&mut self.nodes[i].raft).store.wl().append(&ents).unwrap();
        }
        let committed = rd.take_committed_entries();
        if !committed.is_empty() {
            let d: Vec<String> = committed.iter().map(ent_desc).collect();
            line += &format!(" committed=[{}]", d.join(","));
        }
        // cfg 5 (A9): configuration entries are applied in log order, before the advance
        for e in &committed {
            if let Some(l) = self.apply_cc(i, e) { line += &format!("\n  {}", l); }
        }
        // cfg 4 (A8): the read states a Ready hands the host (index, context)
        if !rd.read_states().is_empty() {
            let d: Vec<String> = rd.read_states().iter().map(|rs| format!("({},{:x})", rs.index, fnv(&rs.request_ctx[..]))).collect();
            line += &format!(" reads=[{}]", d.join(","));
        }
        let mut msgs = rd.take_messages();
        // cfg 11 (A12): the split API. The host wrote the Ready to its store above (raft-rs
        // reads the log back from it), sends what a leader may send before persisting, applied
        // the committed entries, and reports the Ready persisted later (`persist`, in order);
        // a follower's messages (`persisted_messages`) wait for that report.
        // [A13] A fidelity test only: a leader's early send is outside the crash gate (B45),
        // so this run checks that the port behaves as raft-rs, not a covered host.
        if self.cfg_kind == 11 {
            let number = rd.number();
            let later = rd.take_persisted_messages();
            self.nodes[i].advance_append_async(rd);
            self.nodes[i].advance_apply();
            line += &format!(" async#{}", number);
            self.pending[i].push(PendingReady { number, hs: hs_taken, entries: ents, msgs: later });
            for m in &msgs {
                line += &format!("\n  send {}", msg_desc(m));
            }
            self.emit(line);
            self.queue.extend(msgs);
            return;
        }
        msgs.extend(rd.take_persisted_messages());
        let mut light = self.nodes[i].advance(rd);
        if let Some(ci) = light.commit_index() {
            line += &format!(" light_commit={}", ci);
        }
        let lc = light.take_committed_entries();
        if !lc.is_empty() {
            let d: Vec<String> = lc.iter().map(ent_desc).collect();
            line += &format!(" light_committed=[{}]", d.join(","));
        }
        for e in &lc {
            if let Some(l) = self.apply_cc(i, e) { line += &format!("\n  {}", l); }
        }
        msgs.extend(light.take_messages());
        self.nodes[i].advance_apply();
        for m in &msgs {
            line += &format!("\n  send {}", msg_desc(m));
        }
        self.emit(line);
        self.queue.extend(msgs);
    }

    /// cfg 11 (A12): the host reports its oldest unreported Ready persisted: the durable copy
    /// of the store (what a restart reads back) takes its hard state and entries, raft-rs is
    /// told (`on_persist_ready`), and the messages that waited for it go out.
    fn persist(&mut self, i: usize) {
        if self.pending[i].is_empty() { return; }
        let p = self.pending[i].remove(0);
        if let Some(hs) = &p.hs { self.durable_hs[i] = hs.clone(); }
        if let Some(first) = p.entries.first() {
            let idx = first.index;
            self.durable_entries[i].retain(|e| e.index < idx);
            self.durable_entries[i].extend(p.entries.iter().cloned());
        }
        self.nodes[i].on_persist_ready(p.number);
        let last = self.durable_entries[i].last().map(|e| e.index).unwrap_or(0);
        let mut line = format!("persist n{} #{} durable_commit={} durable_last={}", i + 1, p.number, self.durable_hs[i].commit, last);
        for m in &p.msgs {
            line += &format!("\n  send {}", msg_desc(m));
        }
        self.emit(line);
        self.queue.extend(p.msgs);
    }

    /// cfg 11 (A12): the store a restart reads: what the host reported persisted.
    #[allow(unused_mut)] // upstream's `wl` takes `&self`, the port's `&mut self`
    fn durable_store(&self, i: usize) -> MemStorage {
        let voters: Vec<u64> = (1..=self.nodes.len() as u64).collect();
        let mut s = MemStorage::new_with_conf_state(ConfState::from((voters, vec![])));
        if !self.durable_entries[i].is_empty() { s.wl().append(&self.durable_entries[i]).unwrap(); }
        s.wl().set_hardstate(self.durable_hs[i].clone());
        s
    }

    /// cfg 5 (A9): apply a committed configuration entry (the host's duty,
    /// raft-rs's `apply_conf_change` contract); the resulting voters, sorted.
    fn apply_cc(&mut self, i: usize, e: &Entry) -> Option<String> {
        // a leader does not apply its own removal (raft-rs lets the host reject a change by not
        // applying it; applying this one aborts the leader later, Finding 5 -- the certificate's
        // host contract `apply_pre` keeps it outside the gate, B35). Both builds skip alike.
        let allow_self = std::env::var("DIFF_ALLOW_SELF_REMOVAL").is_ok();
        if !allow_self && self.nodes[i].raft.state == StateRole::Leader {
            let d = cc_desc(e);
            if d == format!("cc[RemoveNode({})]", i + 1) || d == format!("ccv2[Auto:RemoveNode({})]", i + 1)
                || d == format!("cc[AddLearnerNode({})]", i + 1) || d == format!("ccv2[Auto:AddLearnerNode({})]", i + 1) {
                return Some(format!("apply_cc n{} {} skipped(leader self-removal)", i + 1, d));
            }
            // cfg 7 (A9-2): likewise a leave of a joint configuration whose incoming half the
            // leader is not in (the same abort; `apply_pre`'s leave clause, B35)
            if d == "ccv2[Auto:]" {
                let cs = self.nodes[i].raft.prs().conf().to_conf_state();
                if !cs.voters.contains(&(i as u64 + 1)) {
                    return Some(format!("apply_cc n{} {} skipped(leader leaves without a vote)", i + 1, d));
                }
            }
        }
        let r = match e.get_entry_type() {
            EntryType::EntryConfChange => {
                let mut cc = ConfChange::default();
                cc.merge_from_bytes(&e.data[..]).unwrap();
                self.nodes[i].apply_conf_change(&cc)
            }
            EntryType::EntryConfChangeV2 => {
                let mut cc = ConfChangeV2::default();
                cc.merge_from_bytes(&e.data[..]).unwrap();
                self.nodes[i].apply_conf_change(&cc)
            }
            _ => return None,
        };
        Some(match r {
            Ok(cs) => {
                let mut v = cs.voters.clone(); v.sort();
                let mut o = cs.voters_outgoing.clone(); o.sort();
                let mut l = cs.learners.clone(); l.sort();
                let mut ln = cs.learners_next.clone(); ln.sort();
                let mut line = format!("apply_cc n{} {} => voters={:?}", i + 1, cc_desc(e), v);
                if !o.is_empty() { line += &format!(" outgoing={:?} auto_leave={}", o, cs.auto_leave as u8); }
                if !l.is_empty() { line += &format!(" learners={:?}", l); }
                if !ln.is_empty() { line += &format!(" learners_next={:?}", ln); }
                line
            }
            Err(err) => format!("apply_cc n{} {} => Err({:?})", i + 1, cc_desc(e), err),
        })
    }

    fn deliver(&mut self, m: Message, tag: &str) {
        let to = m.to as usize;
        let from = m.from as usize;
        let desc = msg_desc(&m);
        if to < 1 || to > self.nodes.len() || self.isolated[to - 1] || (from >= 1 && from <= self.nodes.len() && self.isolated[from - 1]) {
            self.emit(format!("{} dropped(isolated) {}", tag, desc));
            return;
        }
        let r = self.nodes[to - 1].step(m);
        self.emit(format!("{} {} => {:?}", tag, desc, r.map_err(|e| format!("{:?}", e)).err().unwrap_or_default()));
    }

    fn state_dump(&mut self, step: usize) {
        let mut line = format!("state@{}", step);
        for (i, n) in self.nodes.iter().enumerate() {
            let cs = n.raft.prs().conf().to_conf_state();
            let mut voters = cs.voters.clone();
            voters.sort();
            let mut outgoing = cs.voters_outgoing.clone();
            outgoing.sort();
            let mut learners = cs.learners.clone();
            learners.sort();
            let mut joint = if outgoing.is_empty() { String::new() } else { format!(" outgoing={:?}", outgoing) };
            if !learners.is_empty() { joint += &format!(" learners={:?}", learners); }
            line += &format!(
                " n{}[term={} lead={} role={:?} vote={} commit={} applied={} first={} last={} iso={} voters={:?}{}]",
                i + 1, n.raft.term, n.raft.leader_id, n.raft.state, n.raft.vote,
                n.raft.raft_log.committed, n.raft.raft_log.applied,
                n.raft.raft_log.first_index(), n.raft.raft_log.last_index(), self.isolated[i] as u8, voters, joint
            );
        }
        self.emit(line);
    }
}

pub fn run(n: u64, cfg_kind: u32, seed: u64, steps: usize) -> Vec<String> {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32_D192_ED03);
    let mut sc = Scenario::new(n, cfg_kind);
    sc.emit(format!("scenario n={} cfg={} seed={} steps={}", n, cfg_kind, seed, steps));
    for step in 0..steps {
        // partitions are timed: heal when their window ends
        for i in 0..sc.isolated.len() {
            if sc.isolated[i] && sc.iso_until[i] <= step {
                sc.isolated[i] = false;
                sc.emit(format!("heal n{}", i + 1));
            }
        }
        let op = rng.below(100);
        let node = rng.below(n) as usize;
        // cfg 3 (A7-4): leader transfers, asked of a random node for a random target
        if cfg_kind == 3 && step > 300 && rng.below(40) == 0 {
            let target = rng.below(n) + 1;
            sc.nodes[node].transfer_leader(target);
            sc.emit(format!("transfer n{} -> n{}", node + 1, target));
        }
        // cfg 4 (A8): read requests with unique contexts, asked of a random node
        // (a follower forwards to its leader; the leader answers by quorum)
        if cfg_kind == 4 && step > 200 && rng.below(12) == 0 {
            let ctx = format!("read-{}-{}", node + 1, step).into_bytes();
            sc.nodes[node].read_index(ctx);
            sc.emit(format!("read_index n{} step={}", node + 1, step));
        }
        // cfg 5 (A9): single-node membership changes -- one of the initial ids added or
        // removed (v1 or v2 payload), proposed at a random node; the ids stay the universe
        if cfg_kind == 5 && step > 300 && rng.below(50) == 0 {
            let target = rng.below(n) + 1;
            let add = rng.below(2) == 0;
            let v2 = rng.below(2) == 0;
            let ty = if add { ConfChangeType::AddNode } else { ConfChangeType::RemoveNode };
            // a leader's own removal is not proposed: raft-rs (and the port, faithfully) then
            // aborts in `on_persist_entries` (findings.md Finding 5, witnessed here first; gate
            // row B35). `DIFF_ALLOW_SELF_REMOVAL=1` lifts the guard to reproduce the abort.
            let allow_self = std::env::var("DIFF_ALLOW_SELF_REMOVAL").is_ok();
            if !allow_self && !add && sc.nodes[node].raft.leader_id == target {
                sc.emit(format!("propose_cc n{} RemoveNode({}) skipped(leader)", node + 1, target));
            } else {
            let r = if v2 {
                let mut single = ConfChangeSingle::default();
                single.node_id = target;
                single.change_type = ty;
                let mut cc = ConfChangeV2::default();
                cc.changes.push(single);
                sc.nodes[node].propose_conf_change(vec![], cc)
            } else {
                let mut cc = ConfChange::default();
                cc.node_id = target;
                cc.change_type = ty;
                sc.nodes[node].propose_conf_change(vec![], cc)
            };
            sc.emit(format!("propose_cc n{} {:?}({}) v{} => {:?}", node + 1, ty, target, if v2 { 2 } else { 1 },
                r.map_err(|e| format!("{:?}", e)).err().unwrap_or_default()));
            }
        }
        // cfg 7 (A9-2): joint membership changes -- two voter changes of the initial ids in
        // one entry, under a random transition (Auto and Implicit leave by themselves once
        // applied, Explicit waits for a leave), or, at a node that sees a joint configuration,
        // an explicit leave; proposed at a random node. Changes the changer refuses (a simple
        // change while joint, a leave while stable, no voters left) exercise the error path in
        // both builds alike. The ids stay the universe.
        if cfg_kind == 7 && step > 300 && rng.below(50) == 0 {
            let joint = !sc.nodes[node].raft.prs().conf().to_conf_state().voters_outgoing.is_empty();
            let leave = joint && rng.below(2) == 0;
            let mut cc = ConfChangeV2::default();
            if !leave {
                for _ in 0..2 {
                    let mut single = ConfChangeSingle::default();
                    single.node_id = rng.below(n) + 1;
                    single.change_type = if rng.below(2) == 0 { ConfChangeType::AddNode } else { ConfChangeType::RemoveNode };
                    cc.changes.push(single);
                }
                cc.transition = match rng.below(3) {
                    0 => ConfChangeTransition::Auto,
                    1 => ConfChangeTransition::Implicit,
                    _ => ConfChangeTransition::Explicit,
                };
            }
            let desc: Vec<String> = cc.changes.iter().map(|c| format!("{:?}({})", c.change_type, c.node_id)).collect();
            let r = sc.nodes[node].propose_conf_change(vec![], cc.clone());
            sc.emit(format!("propose_cc n{} ccv2[{:?}:{}] => {:?}", node + 1, cc.transition, desc.join(","),
                r.map_err(|e| format!("{:?}", e)).err().unwrap_or_default()));
        }
        // cfg 8 (A9-2, learners): learner changes of the initial ids -- a node made a learner
        // (a fresh learner or a demoted voter), promoted (AddNode) or removed, as a simple change
        // (v1 or v2), or two such changes in one joint entry under a random transition, or a
        // leave at a node that sees a joint configuration. A leader's own demotion is not
        // applied (both builds alike, like its removal in cfg 5).
        if cfg_kind == 8 && step > 300 && rng.below(40) == 0 {
            let joint = !sc.nodes[node].raft.prs().conf().to_conf_state().voters_outgoing.is_empty();
            let kind = rng.below(4);
            let pick = |rng: &mut Rng| match rng.below(4) {
                0 | 1 => ConfChangeType::AddLearnerNode,
                2 => ConfChangeType::AddNode,
                _ => ConfChangeType::RemoveNode,
            };
            if joint && kind == 0 {
                let cc = ConfChangeV2::default();
                let r = sc.nodes[node].propose_conf_change(vec![], cc);
                sc.emit(format!("propose_cc n{} ccv2[Auto:] => {:?}", node + 1, r.map_err(|e| format!("{:?}", e)).err().unwrap_or_default()));
            } else if kind <= 1 {
                let target = rng.below(n) + 1;
                let ty = pick(&mut rng);
                let v2 = rng.below(2) == 0;
                let r = if v2 {
                    let mut single = ConfChangeSingle::default();
                    single.node_id = target;
                    single.change_type = ty;
                    let mut cc = ConfChangeV2::default();
                    cc.changes.push(single);
                    sc.nodes[node].propose_conf_change(vec![], cc)
                } else {
                    let mut cc = ConfChange::default();
                    cc.node_id = target;
                    cc.change_type = ty;
                    sc.nodes[node].propose_conf_change(vec![], cc)
                };
                sc.emit(format!("propose_cc n{} {:?}({}) v{} => {:?}", node + 1, ty, target, if v2 { 2 } else { 1 },
                    r.map_err(|e| format!("{:?}", e)).err().unwrap_or_default()));
            } else {
                let mut cc = ConfChangeV2::default();
                for _ in 0..2 {
                    let mut single = ConfChangeSingle::default();
                    single.node_id = rng.below(n) + 1;
                    single.change_type = pick(&mut rng);
                    cc.changes.push(single);
                }
                cc.transition = match rng.below(3) {
                    0 => ConfChangeTransition::Auto,
                    1 => ConfChangeTransition::Implicit,
                    _ => ConfChangeTransition::Explicit,
                };
                let desc: Vec<String> = cc.changes.iter().map(|c| format!("{:?}({})", c.change_type, c.node_id)).collect();
                let r = sc.nodes[node].propose_conf_change(vec![], cc.clone());
                sc.emit(format!("propose_cc n{} ccv2[{:?}:{}] => {:?}", node + 1, cc.transition, desc.join(","),
                    r.map_err(|e| format!("{:?}", e)).err().unwrap_or_default()));
            }
        }
        // cfg 6 (A9+): flow control at run time -- a peer's in-flight window resized
        // (0 pauses it), or every idle window's buffer freed
        if cfg_kind == 6 && step > 200 && rng.below(25) == 0 {
            if rng.below(2) == 0 {
                let target = rng.below(n) + 1;
                let cap = rng.below(4) as usize;
                sc.nodes[node].raft.adjust_max_inflight_msgs(target, cap);
                sc.emit(format!("adjust_inflight n{} -> n{} cap={}", node + 1, target, cap));
            } else {
                sc.nodes[node].raft.maybe_free_inflight_buffers();
                sc.emit(format!("free_inflight n{}", node + 1));
            }
        }
        // cfg 9 (A10): log compaction at run time -- a node's store compacted up to its
        // applied index (raft-rs's `compact` contract: never past `applied`); a follower
        // that fell behind (the partitions) then gets a snapshot from its leader
        if cfg_kind == 9 && step > 200 && rng.below(15) == 0 {
            let applied = sc.nodes[node].raft.raft_log.applied;
            let first = sc.nodes[node].raft.raft_log.first_index();
            if applied > first {
                log_mut(&mut sc.nodes[node].raft).store.wl().compact(applied).unwrap();
                sc.emit(format!("compact n{} to {}", node + 1, applied));
            }
        }
        // cfg 10 (A11): crash and restart at run time -- a node is rebuilt from its store
        // alone (the hard state, entries, snapshot and conf state the host persisted, with
        // the applied index its state machine had); role, votes, progress and any
        // unpersisted Ready are gone. Messages already in flight still reach it.
        // cfg 11 (A12): likewise, from the durable copy of the store (the Readies the host
        // reported persisted); the Readies it had not reported are lost with the crash.
        if (cfg_kind == 10 || cfg_kind == 11) && step > 200 && rng.below(60) == 0 {
            let applied = sc.nodes[node].raft.raft_log.applied;
            let mut cfg = node_config(node as u64 + 1, cfg_kind);
            cfg.applied = applied;
            if cfg_kind == 11 && applied > sc.durable_hs[node].commit {
                // the state machine is ahead of the persisted commit index (the window
                // apply-unpersisted opens, or a commit index the host had not reported yet):
                // the certificate refuses such a store (B49) and the plain `advance` loop aborts
                // on it (Finding 1); both builds skip the restart alike
                sc.emit(format!("restart n{} skipped(applied={} > durable_commit={})", node + 1, applied, sc.durable_hs[node].commit));
            } else {
                let storage = if cfg_kind == 11 {
                    sc.pending[node].clear();
                    sc.durable_store(node)
                } else {
                    sc.nodes[node].raft.raft_log.store.clone()
                };
                sc.nodes[node] = restart_node(&cfg, storage, &logger());
                sc.emit(format!("restart n{} applied={}", node + 1, applied));
            }
        }
        // cfg 11 (A12): apply-unpersisted at a leader, with the split API (`ready`): a leader
        // hands out committed entries up to 4 past its persisted position (the setter at a
        // leader, raft-rs's scope; the library zeroes it on demotion), and the host reports
        // Readies persisted on a delay
        if cfg_kind == 11 {
            if sc.nodes[node].raft.state == StateRole::Leader && sc.nodes[node].raft.raft_log.max_apply_unpersisted_log_limit == 0 {
                sc.nodes[node].raft.set_max_apply_unpersisted_log_limit(4);
                sc.emit(format!("apply_unpersisted n{} limit=4", node + 1));
            }
            // a leader reports late (it keeps sixteen Readies unreported, most of them carrying
            // only heartbeats), so that its persisted position lags what the followers commit
            // for it and the limit takes effect
            let late = sc.nodes[node].raft.state == StateRole::Leader && sc.pending[node].len() < 16;
            if rng.below(4) != 0 && !late { sc.persist(node); }
        }
        if op < 30 {
            // the clock ticks for everyone
            let mut line = String::from("tick");
            for i in 0..sc.nodes.len() {
                let r = sc.nodes[i].tick();
                line += &format!(" n{}={}", i + 1, r as u8);
            }
            sc.emit(line);
        } else if op < 60 {
            // the network drains in bursts (one message per op starves the cluster)
            let k = 1 + rng.below(8) as usize;
            if sc.queue.is_empty() {
                sc.emit("deliver none".to_string());
            }
            for _ in 0..k {
                if sc.queue.is_empty() { break; }
                let m = sc.queue.remove(0);
                sc.deliver(m, "deliver");
            }
        } else if op < 80 {
            for i in 0..sc.nodes.len() {
                sc.ready(i);
            }
        } else if op < 94 {
            let len = rng.below(600) as usize;
            let byte = (rng.next() & 0xff) as u8;
            let r = sc.nodes[node].propose(vec![byte], vec![byte; len]);
            sc.emit(format!("propose n{} len={} => {:?}", node + 1, len, r.map_err(|e| format!("{:?}", e)).err().unwrap_or_default()));
        } else if op < 96 {
            if !sc.queue.is_empty() {
                let m = sc.queue.remove(0);
                sc.emit(format!("drop {}", msg_desc(&m)));
            }
        } else if op < 98 {
            if !sc.queue.is_empty() {
                let m = sc.queue[0].clone();
                sc.deliver(m, "duplicate");
            }
        } else if op < 99 {
            // a partition of 30..130 steps, only after the cluster had time to elect
            if step > 300 && !sc.isolated[node] {
                sc.isolated[node] = true;
                sc.iso_until[node] = step + 30 + rng.below(100) as usize;
                sc.emit(format!("isolate n{} until {}", node + 1, sc.iso_until[node]));
            }
        } else {
            let r = sc.nodes[node].campaign();
            sc.emit(format!("campaign n{} => {:?}", node + 1, r.map_err(|e| format!("{:?}", e)).err().unwrap_or_default()));
        }
        if step % 200 == 199 {
            sc.state_dump(step);
        }
    }
    // settle: heal, drain
    for i in 0..sc.isolated.len() { sc.isolated[i] = false; }
    for _ in 0..2000 {
        for i in 0..sc.nodes.len() { while !sc.pending[i].is_empty() { sc.persist(i); } } // cfg 11
        if sc.queue.is_empty() && !sc.nodes.iter().any(|nd| nd.has_ready()) { break; }
        for i in 0..sc.nodes.len() { sc.ready(i); }
        while !sc.queue.is_empty() { let m = sc.queue.remove(0); sc.deliver(m, "settle"); }
    }
    sc.state_dump(steps);
    sc.out
}

pub fn main() {
    let n: u64 = std::env::var("DIFF_N").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    let cfg: u32 = std::env::var("DIFF_CFG").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    let seed: u64 = std::env::var("DIFF_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let steps: usize = std::env::var("DIFF_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    for line in run(n, cfg, seed, steps) {
        println!("{}", line);
    }
}
