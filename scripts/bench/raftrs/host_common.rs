// A6 host: one raft-rs node per process, a TCP transport between them, and the
// Ready discipline the certificate assumes. Compiled against the verified port
// only (see host.rs); the prelude is the same as the benchmark's.
//
// What this host guarantees, and why the composition theorem needs it
// (docs/ghost-log/raftrs/composition.md §3):
//   1. every message handed to `step_checked` came off a TCP stream that a peer
//      wrote from its own `Ready` (no fabricated packets; `causal`);
//   2. a `Ready` is persisted -- hard state, then entries -- before any of its
//      messages is sent (B23: a vote is sent after the request's Ready is stable);
//   3. entries are applied in commit order and `advance_apply` runs after each
//      `Ready`, so the apply cursor stays inside `[applied, committed]`;
//   4. the configuration is static and identical on every node.
// Everything else (timing, proposals, when to call `ready`) is the host's choice
// and does not touch safety.
use super::prelude::*;
use std::collections::HashMap;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

// ---------------------------------------------------------------------------
// Wire encoding: length-prefixed, fixed field order, no external codec. The
// fields are exactly `Message` / `Entry`; a snapshot never travels (gated).
// ---------------------------------------------------------------------------

fn put_u64(v: &mut Vec<u8>, x: u64) { v.extend_from_slice(&x.to_le_bytes()); }
fn put_bytes(v: &mut Vec<u8>, b: &[u8]) { put_u64(v, b.len() as u64); v.extend_from_slice(b); }

struct Cur<'a> { b: &'a [u8], p: usize }
impl<'a> Cur<'a> {
    fn u8(&mut self) -> Option<u8> { let x = *self.b.get(self.p)?; self.p += 1; Some(x) }
    fn u64(&mut self) -> Option<u64> {
        let s = self.b.get(self.p..self.p + 8)?; self.p += 8;
        Some(u64::from_le_bytes(s.try_into().unwrap()))
    }
    fn bytes(&mut self) -> Option<Vec<u8>> {
        let n = self.u64()? as usize; let s = self.b.get(self.p..self.p + n)?; self.p += n; Some(s.to_vec())
    }
}

fn msg_type_code(t: MessageType) -> u8 { t as u8 }
fn msg_type_from(c: u8) -> Option<MessageType> {
    use MessageType::*;
    Some(match c {
        0 => MsgHup, 1 => MsgBeat, 2 => MsgPropose, 3 => MsgAppend, 4 => MsgAppendResponse,
        5 => MsgRequestVote, 6 => MsgRequestVoteResponse, 7 => MsgSnapshot, 8 => MsgHeartbeat,
        9 => MsgHeartbeatResponse, 10 => MsgUnreachable, 11 => MsgSnapStatus, 12 => MsgCheckQuorum,
        13 => MsgTransferLeader, 14 => MsgTimeoutNow, 15 => MsgReadIndex, 16 => MsgReadIndexResp,
        17 => MsgRequestPreVote, 18 => MsgRequestPreVoteResponse, _ => return None,
    })
}

pub fn encode(m: &Message) -> Vec<u8> {
    assert!(m.snapshot.is_none(), "snapshots are outside the gate");
    let mut v = Vec::with_capacity(96);
    v.push(msg_type_code(m.get_msg_type()));
    for x in [m.to, m.from, m.term, m.log_term, m.index, m.commit, m.commit_term, m.request_snapshot, m.reject_hint, m.deprecated_priority] {
        put_u64(&mut v, x);
    }
    put_u64(&mut v, m.priority as u64);
    v.push(m.reject as u8);
    put_bytes(&mut v, &m.context);
    put_u64(&mut v, m.entries.len() as u64);
    for e in &m.entries {
        v.push(e.entry_type as u8);
        put_u64(&mut v, e.term);
        put_u64(&mut v, e.index);
        put_bytes(&mut v, &e.data);
        put_bytes(&mut v, &e.context);
        v.push(e.sync_log as u8);
    }
    v
}

pub fn decode(b: &[u8]) -> Option<Message> {
    let mut c = Cur { b, p: 0 };
    let mut m = Message::default();
    m.set_msg_type(msg_type_from(c.u8()?)?);
    m.to = c.u64()?; m.from = c.u64()?; m.term = c.u64()?; m.log_term = c.u64()?; m.index = c.u64()?;
    m.commit = c.u64()?; m.commit_term = c.u64()?; m.request_snapshot = c.u64()?; m.reject_hint = c.u64()?;
    m.deprecated_priority = c.u64()?;
    m.priority = c.u64()? as i64;
    m.reject = c.u8()? != 0;
    m.context = c.bytes()?.into();
    let n = c.u64()? as usize;
    let mut ents = Vec::with_capacity(n);
    for _ in 0..n {
        let mut e = Entry::default();
        let et = c.u8()?;
        e.entry_type = match et { 0 => EntryType::EntryNormal, 1 => EntryType::EntryConfChange, 2 => EntryType::EntryConfChangeV2, _ => return None };
        e.term = c.u64()?; e.index = c.u64()?;
        e.data = c.bytes()?.into();
        e.context = c.bytes()?.into();
        e.sync_log = c.u8()? != 0;
        ents.push(e);
    }
    m.set_entries(ents);
    if c.p != b.len() { return None; }
    Some(m)
}

// ---------------------------------------------------------------------------
// Transport: one listener per node, one outbound stream per peer (reconnecting),
// frames = u32 length + payload. Delivery only of what a peer wrote (1.).
// ---------------------------------------------------------------------------

enum Event { Msg(Message), Tick, Propose(Vec<u8>), Stop }

fn writer_thread(addr: String, rx: Receiver<Vec<u8>>) {
    let mut stream: Option<TcpStream> = None;
    loop {
        let frame = match rx.recv() { Ok(f) => f, Err(_) => return };
        loop {
            if stream.is_none() {
                match TcpStream::connect(&addr) {
                    Ok(s) => { let _ = s.set_nodelay(true); stream = Some(s); }
                    Err(_) => { thread::sleep(Duration::from_millis(50)); continue; }
                }
            }
            let s = stream.as_mut().unwrap();
            let len = (frame.len() as u32).to_le_bytes();
            if s.write_all(&len).and_then(|_| s.write_all(&frame)).is_ok() { break; }
            stream = None; // dropped connection: reconnect and resend this frame
        }
    }
}

fn reader_thread(mut s: TcpStream, tx: Sender<Event>) {
    let mut len = [0u8; 4];
    loop {
        if s.read_exact(&mut len).is_err() { return; }
        let n = u32::from_le_bytes(len) as usize;
        let mut buf = vec![0u8; n];
        if s.read_exact(&mut buf).is_err() { return; }
        match decode(&buf) {
            Some(m) => { if tx.send(Event::Msg(m)).is_err() { return; } }
            None => eprintln!("host: undecodable frame ({} bytes) dropped", n),
        }
    }
}

pub struct Peers { tx: HashMap<u64, Sender<Vec<u8>>> }
impl Peers {
    fn send(&self, m: &Message) {
        if let Some(tx) = self.tx.get(&m.to) { let _ = tx.send(encode(m)); }
    }
}

// ---------------------------------------------------------------------------
// The node loop
// ---------------------------------------------------------------------------

pub struct Applied { pub index: u64, pub term: u64, pub data: Vec<u8> }

pub struct Options {
    pub id: u64,
    pub peers: Vec<(u64, String)>,   // (id, addr) for every voter, self included
    pub cfg_kind: u32,               // 0 default, 1 pre_vote + check_quorum + 1 KiB messages
    pub tick_ms: u64,
    pub propose_ms: u64,             // 0: never propose
    pub duration_s: u64,
    pub out: String,                 // applied-log file
}

fn make_config(id: u64, cfg_kind: u32) -> Config {
    let mut cfg = Config::new(id);
    cfg.election_tick = 10;
    cfg.heartbeat_tick = 3;
    if cfg_kind == 1 {
        cfg.pre_vote = true;
        cfg.check_quorum = true;
        cfg.max_size_per_msg = 1024;
        cfg.max_inflight_msgs = 4;
    }
    cfg
}

/// One `Ready` cycle in the order the certificate assumes (2., 3.).
fn handle_ready(node: &mut RawNode<MemStorage>, peers: &Peers, applied: &mut Vec<Applied>) -> bool {
    if !node.has_ready() { return false; }
    let mut rd = node.ready();
    // persist first: hard state, then the entries
    if let Some(hs) = rd.hs() {
        let hs = hs.clone();
        log_mut(&mut node.raft).store.wl().set_hardstate(hs);
    }
    assert!(rd.snapshot().is_empty(), "snapshots are outside the gate");
    let ents = rd.take_entries();
    if !ents.is_empty() {
        log_mut(&mut node.raft).store.wl().append(&ents).unwrap();
    }
    // committed entries of this Ready: apply in order
    for e in rd.take_committed_entries() {
        applied.push(Applied { index: e.index, term: e.term, data: e.data.to_vec() });
    }
    // only now the messages go out
    let mut msgs = rd.take_messages();
    msgs.extend(rd.take_persisted_messages());
    let mut light = node.advance_checked(rd).expect("persist contract");
    // [A13 F3, B45] the LightReady's commit index is stored before its messages go out
    // (this proof's host contract, B45 extended: raft-rs itself does not require the commit index
    // to be stored; its certificate carries that commit index)
    if let Some(commit) = light.commit_index() {
        log_mut(&mut node.raft).store.wl().mut_hard_state().commit = commit;
    }
    for e in light.take_committed_entries() {
        applied.push(Applied { index: e.index, term: e.term, data: e.data.to_vec() });
    }
    msgs.extend(light.take_messages());
    node.advance_apply();
    for m in &msgs { peers.send(m); }
    true
}

pub fn run(opts: Options) {
    let voters: Vec<u64> = opts.peers.iter().map(|(id, _)| *id).collect();
    let cs = ConfState::from((voters.clone(), vec![]));
    let storage = MemStorage::new_with_conf_state(cs);
    let cfg = make_config(opts.id, opts.cfg_kind);
    let mut node = RawNode::new_gated(&cfg, storage, &logger()).expect("config inside the gate, empty store");

    let (tx, rx) = channel::<Event>();
    // listener
    let my_addr = opts.peers.iter().find(|(id, _)| *id == opts.id).map(|(_, a)| a.clone()).expect("own address");
    let listener = TcpListener::bind(&my_addr).expect("bind");
    {
        let tx = tx.clone();
        thread::spawn(move || {
            for s in listener.incoming() {
                if let Ok(s) = s { let _ = s.set_nodelay(true); let tx = tx.clone(); thread::spawn(move || reader_thread(s, tx)); }
            }
        });
    }
    // outbound streams
    let mut peers = Peers { tx: HashMap::new() };
    for (id, addr) in &opts.peers {
        if *id == opts.id { continue; }
        let (ptx, prx) = channel::<Vec<u8>>();
        let addr = addr.clone();
        thread::spawn(move || writer_thread(addr, prx));
        peers.tx.insert(*id, ptx);
    }
    // ticker
    {
        let tx = tx.clone();
        let ms = opts.tick_ms;
        thread::spawn(move || loop { thread::sleep(Duration::from_millis(ms)); if tx.send(Event::Tick).is_err() { return; } });
    }
    // proposer: a payload naming this node and a sequence number
    if opts.propose_ms > 0 {
        let tx = tx.clone();
        let ms = opts.propose_ms;
        let id = opts.id;
        thread::spawn(move || {
            let mut seq: u64 = 0;
            loop {
                thread::sleep(Duration::from_millis(ms));
                seq += 1;
                let payload = format!("n{}-{}", id, seq).into_bytes();
                if tx.send(Event::Propose(payload)).is_err() { return; }
            }
        });
    }
    // stop timer
    {
        let tx = tx.clone();
        let d = opts.duration_s;
        thread::spawn(move || { thread::sleep(Duration::from_secs(d)); let _ = tx.send(Event::Stop); });
    }

    let mut applied: Vec<Applied> = Vec::new();
    let started = Instant::now();
    let mut stats = (0u64, 0u64, 0u64, 0u64); // msgs in, ticks, proposals accepted, proposals dropped
    loop {
        let ev = match rx.recv() { Ok(e) => e, Err(_) => break };
        match ev {
            Event::Msg(m) => {
                stats.0 += 1;
                // the network boundary: `step_checked` refuses what `step_pre` excludes
                let _ = node.step_checked(m);
            }
            Event::Tick => { stats.1 += 1; node.tick(); }
            Event::Propose(data) => {
                match node.propose(Vec::<u8>::new(), data) { Ok(()) => stats.2 += 1, Err(_) => stats.3 += 1 }
            }
            Event::Stop => break,
        }
        while handle_ready(&mut node, &peers, &mut applied) {}
    }
    // the applied log, one line per entry: index term payload
    let mut f = std::fs::File::create(&opts.out).expect("out file");
    for a in &applied {
        writeln!(f, "{} {} {}", a.index, a.term, String::from_utf8_lossy(&a.data)).unwrap();
    }
    eprintln!(
        "host n{}: {:.1}s, {} msgs in, {} ticks, {} proposals accepted, {} dropped, {} entries applied, final term {} role {:?}",
        opts.id, started.elapsed().as_secs_f64(), stats.0, stats.1, stats.2, stats.3, applied.len(), node.raft.term, node.raft.state
    );
}

pub fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut opts = Options { id: 0, peers: vec![], cfg_kind: 0, tick_ms: 100, propose_ms: 0, duration_s: 10, out: String::new() };
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--id" => { opts.id = args[i + 1].parse().unwrap(); i += 2; }
            "--peers" => {
                for p in args[i + 1].split(',') {
                    let (id, addr) = p.split_once('=').expect("id=addr");
                    opts.peers.push((id.parse().unwrap(), addr.to_string()));
                }
                i += 2;
            }
            "--cfg" => { opts.cfg_kind = args[i + 1].parse().unwrap(); i += 2; }
            "--tick-ms" => { opts.tick_ms = args[i + 1].parse().unwrap(); i += 2; }
            "--propose-ms" => { opts.propose_ms = args[i + 1].parse().unwrap(); i += 2; }
            "--duration" => { opts.duration_s = args[i + 1].parse().unwrap(); i += 2; }
            "--out" => { opts.out = args[i + 1].clone(); i += 2; }
            other => panic!("unknown argument {other}"),
        }
    }
    if opts.out.is_empty() { opts.out = format!("host_n{}.log", opts.id); }
    run(opts);
}
