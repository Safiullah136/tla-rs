// Harness-only adapter, included beside (not substituted for) upstream closest.rs.
// Ordered ranks refer to real PeerIds sorted by the real SHA256/XOR Key distance.
// Snapshot installation is not a reachability proof. Only next() is executed here.
// Times are milliseconds relative to one host Instant, with checked conversion.
pub fn run_snapshot(args: &[String]) -> String {
    assert_eq!(args.len(), 6, "expected k alpha mode now timeout states");
    let k = args[0].parse::<usize>().unwrap();
    let alpha = args[1].parse::<usize>().unwrap();
    let now = args[3].parse::<u64>().unwrap();
    let timeout = args[4].parse::<u64>().unwrap();
    now.checked_add(timeout).expect("tick deadline overflows u64");
    let base = Instant::now();
    let at = |tick| base.checked_add(Duration::from_millis(tick)).expect("host Instant overflow");
    let states: Vec<&str> = if args[5] == "-" { vec![] } else { args[5].split(',').collect() };
    let (target, keys) = crate::fixture(states.len());
    let mut num_waiting = 0;
    let closest_peers = keys.iter().copied().zip(states).map(|(key, state)| {
        let state = match state {
            "N" => PeerState::NotContacted,
            "U" => PeerState::Unresponsive,
            "S" => PeerState::Succeeded,
            "F" => PeerState::Failed,
            value if value.starts_with("W:") => {
                num_waiting += 1;
                PeerState::Waiting(at(value[2..].parse::<u64>().unwrap()))
            }
            _ => panic!("unknown peer state {state}"),
        };
        (key.distance(&target), Peer { key, state })
    }).collect();
    let mut iter = ClosestPeersIter {
        config: ClosestPeersIterConfig {
            parallelism: NonZeroUsize::new(alpha).expect("alpha must be positive"),
            num_results: NonZeroUsize::new(k).expect("k must be positive"),
            peer_timeout: Duration::from_millis(timeout),
        },
        target,
        state: match args[2].as_str() {
            "iterating" => State::Iterating { no_progress: 0 },
            "stalled" => State::Stalled,
            "finished" => State::Finished,
            mode => panic!("unknown iterator mode {mode}"),
        },
        closest_peers,
        num_waiting,
    };
    let poll = match iter.next(at(now)) {
        PeersIterState::Waiting(Some(peer)) => {
            let rank = keys.iter().position(|key| key.preimage() == &*peer).unwrap();
            format!("contact:{rank}")
        }
        PeersIterState::Waiting(None) => "waiting".to_owned(),
        PeersIterState::WaitingAtCapacity => "at_capacity".to_owned(),
        PeersIterState::Finished => "finished".to_owned(),
    };
    assert_eq!(iter.num_waiting(), iter.waiting().count());
    let states = iter.closest_peers.values().map(|peer| {
        let state = match peer.state {
            PeerState::NotContacted => "N".to_owned(),
            PeerState::Unresponsive => "U".to_owned(),
            PeerState::Succeeded => "S".to_owned(),
            PeerState::Failed => "F".to_owned(),
            PeerState::Waiting(deadline) => format!("W:{}", deadline.duration_since(base).as_millis()),
        };
        format!("\"{state}\"")
    }).collect::<Vec<_>>().join(",");
    let mode = match iter.state {
        State::Iterating { .. } => "iterating",
        State::Stalled => "stalled",
        State::Finished => "finished",
    };
    format!("{{\"poll\":\"{poll}\",\"num_waiting\":{},\"finished\":{},\"mode\":\"{mode}\",\"states\":[{states}]}}",
        iter.num_waiting(), iter.is_finished())
}
