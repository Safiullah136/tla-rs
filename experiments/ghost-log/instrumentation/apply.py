#!/usr/bin/env python3
"""Apply the ghost-log instrumentation to a fresh raft-rs checkout.

    git clone --depth 1 https://github.com/tikv/raft-rs.git
    python3 apply.py ./raft-rs

Three edits, none of which touch protocol logic:

  1. copy ir_trace.rs into src/ and declare `mod ir_trace;`
  2. rename `step` to `step_inner` and wrap it — snapshot the marked fields at
     entry and exit, and take the slice of `self.msgs` appended during the call
  3. add the `//@ action` / `//@ effect` annotations used by the design-(3)
     demo (collect_annotations.py, assemble.py)

Idempotent: running twice is a no-op.
"""
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).parent


def patch(path: Path, old: str, new: str, label: str) -> bool:
    src = path.read_text()
    if new in src:
        print(f"  = {label} (already applied)")
        return False
    if old not in src:
        sys.exit(f"  ! {label}: anchor not found — is this raft-rs @ ad13f3d?")
    path.write_text(src.replace(old, new, 1))
    print(f"  + {label}")
    return True


def main() -> None:
    root = Path(sys.argv[1] if len(sys.argv) > 1 else "raft-rs").resolve()
    raft = root / "src" / "raft.rs"
    lib = root / "src" / "lib.rs"
    if not raft.exists():
        sys.exit(f"not a raft-rs checkout: {root}")

    print(f"patching {root}")

    # ---- 1. recorder module ------------------------------------------------
    shutil.copy(HERE / "ir_trace.rs", root / "src" / "ir_trace.rs")
    print("  + src/ir_trace.rs")
    patch(lib, "mod confchange;", "mod confchange;\nmod ir_trace;", "lib.rs: mod ir_trace")

    # ---- 2. step() wrapper -------------------------------------------------
    patch(
        raft,
        """    /// Steps the raft along via a message. This should be called everytime your raft receives a
    /// message from a peer.
    pub fn step(&mut self, m: Message) -> Result<()> {""",
        """    // ---- IR trace instrumentation (experiment) ----------------------------
    // Action boundary = one `step()` call: one message in, N messages out.
    // Records alpha(self) over the marked scalar fields, before and after.

    fn ir_snapshot(&self) -> crate::ir_trace::IrState {
        crate::ir_trace::IrState {
            term: self.term,
            vote: self.vote,
            role: match self.state {
                StateRole::Follower => "Follower",
                StateRole::Candidate => "Candidate",
                StateRole::Leader => "Leader",
                StateRole::PreCandidate => "PreCandidate",
            },
            leader_id: self.leader_id,
            lead_transferee: self.lead_transferee.map(|x| x as i64).unwrap_or(-1),
            pending_conf_index: self.pending_conf_index,
        }
    }

    fn ir_msg(m: &Message) -> crate::ir_trace::IrMsg {
        crate::ir_trace::IrMsg {
            mtype: format!("{:?}", m.get_msg_type()),
            from: m.from,
            to: m.to,
            term: m.term,
            log_term: m.log_term,
            index: m.index,
            commit: m.commit,
            reject: m.reject,
            entries: m.entries.len(),
        }
    }

    /// Steps the raft along via a message. This should be called everytime your raft receives a
    /// message from a peer.
    pub fn step(&mut self, m: Message) -> Result<()> {
        if !crate::ir_trace::enabled() {
            return self.step_inner(m);
        }
        let node = self.id;
        let pre = self.ir_snapshot();
        let input = Self::ir_msg(&m);
        let msg_start = self.msgs.len();
        let r = self.step_inner(m);
        let post = self.ir_snapshot();
        let sent: Vec<_> = if self.msgs.len() >= msg_start {
            self.msgs[msg_start..].iter().map(Self::ir_msg).collect()
        } else {
            Vec::new()
        };
        crate::ir_trace::record(node, &input, &pre, &post, &sent);
        r
    }

    fn step_inner(&mut self, m: Message) -> Result<()> {""",
        "raft.rs: step() wrapper + ir_snapshot + ir_msg",
    )

    # ---- 3. annotations for the design-(3) demo ----------------------------
    effects = [
        (
            "    pub fn reset(&mut self, term: u64) {",
            "    //@ effect reset(t)\n"
            "    //@   assign term := t; vote := 0; leader_id := 0\n",
            "reset",
        ),
        (
            "    pub fn become_follower(&mut self, term: u64, leader_id: u64) {",
            "    //@ effect become_follower(t, l)\n"
            "    //@   assign term := t; vote := 0; leader_id := l; role := Follower\n",
            "become_follower",
        ),
        (
            "    pub fn become_candidate(&mut self) {",
            "    //@ effect become_candidate()\n"
            "    //@   assign term := term + 1; vote := self_id; leader_id := 0; role := Candidate\n",
            "become_candidate",
        ),
        (
            "    pub fn become_pre_candidate(&mut self) {",
            "    //@ effect become_pre_candidate()\n"
            "    //@   assign leader_id := 0; role := PreCandidate\n",
            "become_pre_candidate",
        ),
        (
            "    pub fn become_leader(&mut self) {",
            "    //@ effect become_leader()\n"
            "    //@   assign leader_id := self_id; role := Leader\n",
            "become_leader",
        ),
    ]
    for anchor, ann, name in effects:
        patch(raft, anchor, ann + anchor, f"raft.rs: //@ effect {name}")

    actions = [
        (
            """                {
                    self.become_follower(m.term, m.from);
                } else {
                    self.become_follower(m.term, INVALID_ID);
                }""",
            """                {
                    //@ action StepDownToLeader
                    //@   guard  m.term > term
                    //@   do     become_follower(m.term, m.from)
                    self.become_follower(m.term, m.from);
                } else {
                    //@ action StepDown
                    //@   guard  m.term > term
                    //@   do     become_follower(m.term, 0)
                    self.become_follower(m.term, INVALID_ID);
                }""",
            "StepDown / StepDownToLeader",
        ),
        (
            """                    self.log_vote_approve(&m);""",
            """                    //@ action GrantVote
                    //@   guard  vote == 0 || vote == m.from
                    //@   assign vote := m.from
                    //@   send   MsgRequestVoteResponse{to: m.from, term: m.term, reject: FALSE}
                    self.log_vote_approve(&m);""",
            "GrantVote",
        ),
        (
            """        let (vote_msg, term) = if campaign_type == CAMPAIGN_PRE_ELECTION {
            self.become_pre_candidate();""",
            """        let (vote_msg, term) = if campaign_type == CAMPAIGN_PRE_ELECTION {
            //@ action StartPreElection
            //@   guard  role != Leader
            //@   do     become_pre_candidate()
            //@   send   MsgRequestPreVote{term: term + 1}
            self.become_pre_candidate();""",
            "StartPreElection",
        ),
        (
            """        } else {
            self.become_candidate();
            (MessageType::MsgRequestVote, self.term)""",
            """        } else {
            //@ action StartElection
            //@   guard  role != Leader
            //@   do     become_candidate()
            //@   send   MsgRequestVote{term: term + 1}
            self.become_candidate();
            (MessageType::MsgRequestVote, self.term)""",
            "StartElection",
        ),
        (
            """                } else {
                    self.become_leader();
                    self.bcast_append();""",
            """                } else {
                    //@ action BecomeLeader
                    //@   guard  role == Candidate
                    //@   do     become_leader()
                    //@   send   MsgAppend{term: term}
                    self.become_leader();
                    self.bcast_append();""",
            "BecomeLeader",
        ),
        (
            """            MessageType::MsgAppend => {
                self.election_elapsed = 0;
                self.leader_id = m.from;""",
            """            MessageType::MsgAppend => {
                //@ action AcceptLeader
                //@   guard  m.term == term
                //@   assign leader_id := m.from
                self.election_elapsed = 0;
                self.leader_id = m.from;""",
            "AcceptLeader",
        ),
    ]
    for old, new, name in actions:
        patch(raft, old, new, f"raft.rs: //@ action {name}")

    print("\ndone. next:")
    print(f"  cd {root} && cargo build")
    print(f"  IR_TRACE=/tmp/ir.jsonl cargo test --package harness")


if __name__ == "__main__":
    main()
