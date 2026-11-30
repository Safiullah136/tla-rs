#!/usr/bin/env python3
"""[OCH-7] The channel table of the OpenRaft port: every way the reference host reaches into the node is classified,
and the table is checked against the host's code.

OpenRaft has no sealed surface: the port's carrier (`CoreProtocol`) and its `Engine` keep their fields `pub`
(docs/ghost-log/openraft/coupling.md 2.19), and the host is upstream's `RaftCore` text, kept outside the verified
region (`scripts/bench/openraft/diff/port_prelude.rs`). So the positions are not the parameters of a public API, as
for raft-rs (`scripts/raftrs_channel_lint.py`), but the accesses the host makes: every distinct `core.<path>` it
writes, a call or a field.

Each access has one kind:
  step      a verified function of the port, whose contract keeps the invariant; the note names the I/O records its
            contract speaks of (`gsent`, `grecvd`, `gstore`, `greq`)
  read      the host reads the node's state directly: nothing states the value as a projection of the replay
  write     the host writes the node's state or drains one of its queues directly: outside the verified region, bound
            by a trusted row at most
  config    a configuration constant

`read` and `write` are the open positions; each has its reason beside it. The lint fails when the host makes an
access the table does not list, or the table lists one the host no longer makes, or a `step` names a function the
port does not have. A new way into the node therefore reaches this table before it reaches the gate.

    scripts/openraft_channel_lint.py            # check
    scripts/openraft_channel_lint.py --table    # print the table as Markdown
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HOST = 'scripts/bench/openraft/diff/port_prelude.rs'
ENGINE = 'src/ports/openraft/engine/engine_impl.rs'
CORE = 'src/ports/openraft/core/protocol.rs'

# access -> (kind, where the function is (for a step), note)
TABLE = {
    # the carrier's steps
    '.handle_append_entries_request(': ('step', CORE, 'an AppendEntries request: `grecvd` (the request), `gsent` (the reply); the entries appended are stated one call down, at `Engine::append_entries` (`gstore`, coupling.md 2.20)'),
    '.handle_notification(': ('step', CORE, 'the runtime\'s notifications (a replication reply, a flush, a state machine result, a tick): `grecvd`, `gsent`'),
    '.write_entries(': ('step', CORE, 'a client\'s write: `greq` (the payloads), `gstore` (the batch), the log grown by them (2.20, 2.21)'),
    '.send_heartbeat(': ('step', CORE, 'queues the heartbeat command; nothing is handed out here (`gsent` unchanged): the heartbeats cross in `broadcast_heartbeat`'),
    '.handle_get_linearizer(': ('step', CORE, 'a linearizable read request; keeps the invariant, the read\'s reply leaves through the trusted read queue'),
    '.change_membership(': ('step', CORE, 'a membership change request; becomes a payload of `write_entries`; its own contract names no record'),
    '.append_membership(': ('step', CORE, 'a membership payload, through `write_entries`; `gsent` and `grecvd` unchanged'),
    '.fail_pending_reads(': ('step', CORE, 'pending reads failed; keeps the invariant'),
    # the Engine's steps the host calls directly
    '.engine.handle_vote_req(': ('step', ENGINE, 'a vote request: `grecvd`, and the reply it returns is on `gsent`'),
    '.engine.handle_pre_vote_req(': ('step', ENGINE, 'a pre-vote request: the returned reply is on `gsent`; the request is not a message of the specification and `grecvd` is unchanged'),
    '.engine.handle_install_full_snapshot(': ('step', ENGINE, 'a snapshot to install: `grecvd`, `gsent`; the state machine\'s command is recorded on `gstore` without a certificate (2.19)'),
    '.engine.initialize(': ('step', ENGINE, 'the cluster\'s initialization entry; no record moves'),
    '.engine.startup(': ('step', ENGINE, 'the node starts from its stored state: `gsent` (what it sends at once); the restart itself is on trusted rows (K rows 41, 42, 54)'),
    '.engine.elect(': ('step', ENGINE, 'an election: `gsent` (the vote requests)'),
    '.engine.pre_elect(': ('step', ENGINE, 'a pre-vote round: `gsent`'),
    '.engine.elect_by_leadership_transfer(': ('step', ENGINE, 'an election asked for by a leader: `gsent`'),
    '.engine.trigger_transfer_leader(': ('step', ENGINE, 'a leadership transfer; no record moves'),
    # reads
    '.engine.leader_ref(': ('read', None, 'the leader state (its vote, its progress): the host builds metrics and decides whether to send heartbeats'),
    '.engine.leader.is_some(': ('read', None, 'whether the node leads'),
    '.engine.candidate_ref(': ('read', None, 'whether the node is a candidate (metrics)'),
    '.engine.state': ('read', None, 'the whole state, for the metrics the host publishes'),
    '.engine.state.vote_ref(': ('read', None, 'the vote: the condition of a vote reply (its flush), a transfer\'s check'),
    '.engine.state.last_log_id(': ('read', None, 'the last log id: a transfer\'s check'),
    '.engine.state.io_state(': ('read', None, 'the I/O progress: which pending replies are due'),
    '.engine.state.membership_state.effective(': ('read', None, 'the effective membership: the voters, a node\'s address'),
    '.engine.state.membership_state.is_voter_in_effective_or_committed(': ('read', None, 'whether this node may start an election'),
    '.pending_reads.earliest_deadline(': ('read', None, 'the read queue\'s next deadline (trusted queue)'),
    '.id': ('read', None, 'the node\'s id'),
    # writes
    '.engine.output.push_command(': ('write', None, 'the host queues the reply to a vote or pre-vote request itself (`Command::Respond`). `push_command`\'s precondition refuses a command that carries a message (`!net_cmd`); the host is outside the verified region, so nothing checks it. The reply\'s components are on `gsent` since `handle_vote_req` returned it'),
    '.engine.output.pending_responds.drain_satisfied(': ('write', None, 'the host takes the replies whose I/O condition is met and sends them: where a deferred reply leaves the node (K rows 41, 42)'),
    '.engine.output': ('write', None, 'the output, handed with the state to `SnapshotHandler::trigger_snapshot`: a handler called by the host directly'),
    '.client_responders.drain_upto(': ('write', None, 'the host takes the client responders up to the applied index and answers them: the replies to clients cross outside the port (2.19)'),
    '.client_responders.drain_from(': ('write', None, 'as `drain_upto`, for the responders a leader change fails'),
    '.engine.state.log_progress_mut(': ('write', None, 'the host submits the log I/O a storage command stands for (`run_state_machine`, host text): the progress cursor moves outside the port'),
    '.engine.state.apply_progress_mut(': ('write', None, 'as `log_progress_mut`, for the apply cursor'),
    '.engine.state.snapshot_progress_mut(': ('write', None, 'as `log_progress_mut`, for the snapshot cursor'),
    '.engine.state.io_state_mut(': ('write', None, 'the host records a purge as done (`update_purged`)'),
    '.engine.state.vote.disable_lease(': ('write', None, 'the host ends the vote\'s lease on a transfer request'),
    # configuration
    '.config.heartbeat_interval': ('config', None, ''),
    '.config.max_payload_entries': ('config', None, ''),
}

def accesses():
    s = open(os.path.join(ROOT, HOST)).read()
    s = re.sub(r'//[^\n]*', '', s)
    out = set()
    for m in re.finditer(r'\bcore((?:\.[a-z_][a-z_0-9]*)+)(\()?', s):
        out.add(m.group(1) + (m.group(2) or ''))
    return out

bad = []
got = accesses()
for a in sorted(got - set(TABLE)): bad.append('%s: the host reaches `core%s`, which the channel table does not list' % (HOST, a))
for a in sorted(set(TABLE) - got): bad.append('the channel table lists `core%s`, which the host does not use' % a)
src = {}
for a, (kind, where, _) in TABLE.items():
    if kind not in ('step', 'read', 'write', 'config'): bad.append('`core%s`: unknown kind `%s`' % (a, kind))
    if kind == 'step':
        name = a.rstrip('(').split('.')[-1]
        if where not in src: src[where] = open(os.path.join(ROOT, where)).read()
        if not re.search(r'\n    (?:pub(?:\([a-z]+\))? )?fn ' + name + r'\b', src[where]):
            bad.append('`core%s`: no function `%s` in %s' % (a, name, where))

if '--table' in sys.argv:
    print('| access | kind | note |'); print('|---|---|---|')
    for a, (kind, _, note) in TABLE.items(): print('| `core%s` | %s | %s |' % (a.rstrip('('), kind, note))
    sys.exit(0)
if bad:
    print('OpenRaft channels: %d violation(s)' % len(bad))
    for b in bad: print('  ' + b)
    sys.exit(1)
from collections import Counter
c = Counter(k for k, _, _ in TABLE.values())
print('OpenRaft channels: %d accesses of the host (step %d, read %d, write %d, config %d); %d open (read + write), each with its reason; no violation'
      % (len(TABLE), c['step'], c['read'], c['write'], c['config'], c['read'] + c['write']))
