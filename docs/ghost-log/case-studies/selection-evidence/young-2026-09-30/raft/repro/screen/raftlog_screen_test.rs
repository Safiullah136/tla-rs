use crate::test_dsl::dsl::*;

#[test]
#[rustfmt::skip]
fn screen_false_ack() {
    use Command::*;
    use LogEntry::*;
    let a = NodeName(0);
    let b = NodeName(1);
    let c = NodeName(2);
    let (mut service, _cluster) = build_complete_graph(&[a, b, c]);
    interpret(&vec![
        RunAllUntilStabilize, Timeout(a), RunAllUntilStabilize,
        Check(a, Pred::IsLeader),
        RecvBan(a, b), RecvBan(a, c), RecvBan(b, a), RecvBan(c, a),
        Propose(a),                                  // one stale, uncommitted entry on a
        Timeout(b), Timeout(c), RunAllUntilStabilize,
        Timeout(b),
        Step(b), Step(c), Step(b), Step(c), Step(b), Step(c),
        Step(b), Step(c), Step(b), Step(c), Step(b), Step(c),
        RecvBan(c, b),                               // c voted for b but never sees b's entries
        RunAllUntilStabilize,
        Check(b, Pred::IsLeader),
        Propose(b), Propose(b), RunAllUntilStabilize,
        Dump(a), Dump(b), Dump(c),
        // reconnect a <-> b
        RecvAllow(b, a), RecvAllow(a, b),
        Heartbeat(b),                                // H1
        Step(a), Step(a), Step(a), Step(a),          // a steps down, replies its local tail
        Dump(a),
        Step(b),                                     // b: mismatch -> probe P at the (index 1) position
        Step(b),
        Heartbeat(b),                                // H2, queued behind P
        Step(a), Step(a), Step(a), Step(a),
        Dump(a),
        Step(b), Step(b), Step(b), Step(b),
        Dump(b),
        StepAll(200),
        Dump(a), Dump(b), Dump(c),
        // b (which believes Noop(4)@1 committed) is partitioned; a and c elect a new leader.
        RecvBan(a, b), RecvBan(b, a), RecvBan(b, c), RecvBan(c, b),
        RecvAllow(a, c), RecvAllow(c, a),
        Timeout(a), Timeout(c), StepAll(100), Timeout(a), StepAll(100), RunAllUntilStabilize,
        Check(a, Pred::IsLeader), Propose(a), RunAllUntilStabilize,
        Dump(a), Dump(c),
    ], &mut service);
}

#[test]
#[rustfmt::skip]
fn screen_fig8_off_by_one() {
    use Command::*;
    use crate::test_dsl::impl_io::SAVE_DELAY;
    let a = NodeName(0);
    let b = NodeName(1);
    let c = NodeName(2);
    let (mut service, _cluster) = build_complete_graph(&[a, b, c]);
    interpret(&vec![
        RunAllUntilStabilize, Timeout(a), RunAllUntilStabilize,
        Check(a, Pred::IsLeader),
        RecvBan(a, b), RecvBan(a, c), RecvBan(c, a),
        Propose(a), RunAllUntilStabilize,            // Com(2)@1 reaches b only; uncommitted
        Dump(b), Dump(c),
        RecvBan(b, a),
        Timeout(b), Timeout(c), RunAllUntilStabilize,
        Timeout(b),
    ], &mut service);
    // From now on node-1's log appends take 1000 polls (a slow local disk).
    SAVE_DELAY.with(|d| *d.borrow_mut() = Some(("node-1".to_string(), 1000)));
    interpret(&vec![
        Step(b), Step(c), Step(b), Step(c), Step(b), Step(c),
        Step(b), Step(c), Step(b), Step(c), Step(b), Step(c),
        Check(b, Pred::IsLeader),
        Heartbeat(b),
        StepAll(20),
        Dump(b), Dump(c),
    ], &mut service);
}
