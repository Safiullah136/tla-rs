// IR trace recorder — experiment for the ghost-log refinement design.
//
// Copy this file to `raft-rs/src/ir_trace.rs` and add `mod ir_trace;` to lib.rs.
// See ../apply.py, which does both plus the step() wrapper.
//
// Records one IR record per action boundary, following the design:
//   - action boundary = message recv (Raft::step)
//   - recorded content = incoming message, marked-state pre/post, outgoing messages
//
// Marked protocol state (scalar subset of RaftCore):
//   term, vote, role, leader_id, lead_transferee, pending_conf_index
// Deliberately NOT marked: raft_log (spans the Storage trait + unstable), timers, config.

use std::fs::OpenOptions;
use std::io::Write;
use std::sync::{Mutex, OnceLock};

/// The abstract state alpha(self) over marked fields only.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrState {
    pub term: u64,
    pub vote: u64,
    pub role: &'static str,
    pub leader_id: u64,
    pub lead_transferee: i64, // -1 = None
    pub pending_conf_index: u64,
}

impl IrState {
    fn to_json(&self) -> String {
        format!(
            "{{\"term\":{},\"vote\":{},\"role\":\"{}\",\"leader_id\":{},\"lead_transferee\":{},\"pending_conf_index\":{}}}",
            self.term,
            self.vote,
            self.role,
            self.leader_id,
            self.lead_transferee,
            self.pending_conf_index
        )
    }
}

pub struct IrMsg {
    pub mtype: String,
    pub from: u64,
    pub to: u64,
    pub term: u64,
    pub log_term: u64,
    pub index: u64,
    pub commit: u64,
    pub reject: bool,
    pub entries: usize,
}

impl IrMsg {
    fn to_json(&self) -> String {
        format!(
            "{{\"type\":\"{}\",\"from\":{},\"to\":{},\"term\":{},\"log_term\":{},\"index\":{},\"commit\":{},\"reject\":{},\"entries\":{}}}",
            self.mtype,
            self.from,
            self.to,
            self.term,
            self.log_term,
            self.index,
            self.commit,
            self.reject,
            self.entries
        )
    }
}

static SINK: OnceLock<Option<Mutex<std::fs::File>>> = OnceLock::new();

fn sink() -> &'static Option<Mutex<std::fs::File>> {
    SINK.get_or_init(|| {
        std::env::var("IR_TRACE").ok().map(|path| {
            let f = OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
                .expect("cannot open IR_TRACE file");
            Mutex::new(f)
        })
    })
}

#[inline]
pub fn enabled() -> bool {
    sink().is_some()
}

/// Emit one IR record for a completed action.
pub fn record(node: u64, input: &IrMsg, pre: &IrState, post: &IrState, sent: &[IrMsg]) {
    let Some(m) = sink() else { return };
    let sent_json: Vec<String> = sent.iter().map(|s| s.to_json()).collect();
    let line = format!(
        "{{\"node\":{},\"in\":{},\"pre\":{},\"post\":{},\"sent\":[{}]}}\n",
        node,
        input.to_json(),
        pre.to_json(),
        post.to_json(),
        sent_json.join(",")
    );
    if let Ok(mut f) = m.lock() {
        let _ = f.write_all(line.as_bytes());
    }
}
