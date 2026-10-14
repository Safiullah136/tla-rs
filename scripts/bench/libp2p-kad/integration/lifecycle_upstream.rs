// Access-only adapter appended to the pinned closest.rs in the generated crate.
// Full original constructor/callback/scan/result bodies are exercised unchanged.
pub(crate) fn refinement_trace(line: &str) -> String {
    let (target, universe) = crate::refinement_fixture();
    let mut pieces = line.split('|');
    let header = pieces.next().unwrap().split(':').collect::<Vec<_>>();
    let k = header[0].parse::<usize>().unwrap();
    let alpha = header[1].parse::<usize>().unwrap();
    let indices = |text: &str| -> Vec<usize> {
        if text == "-" || text.is_empty() { vec![] }
        else { text.split(',').map(|x| x.parse().unwrap()).collect() }
    };
    let seeds = indices(header[2]);
    let mut iter = ClosestPeersIter::with_config(ClosestPeersIterConfig {
        num_results: std::num::NonZeroUsize::new(k).unwrap(),
        parallelism: std::num::NonZeroUsize::new(alpha).unwrap(),
        peer_timeout: std::time::Duration::from_millis(5),
    }, *target, seeds.into_iter().map(|i| universe[i]));
    let base = web_time::Instant::now();
    let rank = |peer: &libp2p_identity::PeerId| universe.iter().position(|key| key.preimage() == peer).unwrap();
    let snapshot = |iter: &ClosestPeersIter, event: &str| -> String {
        let keys = iter.closest_peers.values().map(|peer| rank(peer.key.preimage())).collect::<Vec<_>>();
        let states = iter.closest_peers.values().map(|peer| match peer.state {
            PeerState::NotContacted => "\"N\"".to_string(),
            PeerState::Unresponsive => "\"U\"".to_string(),
            PeerState::Failed => "\"F\"".to_string(),
            PeerState::Succeeded => "\"S\"".to_string(),
            PeerState::Waiting(deadline) => format!("\"W:{}\"", deadline.duration_since(base).as_millis()),
        }).collect::<Vec<_>>().join(",");
        let mode = match iter.state {
            State::Iterating { no_progress } => format!("I:{no_progress}"),
            State::Stalled => "S".into(),
            State::Finished => "F".into(),
        };
        let results = iter.clone().into_result().map(|peer| rank(&peer)).collect::<Vec<_>>();
        format!("{{\"event\":\"{event}\",\"keys\":{keys:?},\"states\":[{states}],\"waiting\":{},\"mode\":\"{mode}\",\"results\":{results:?}}}", iter.num_waiting)
    };
    let mut events = vec![snapshot(&iter, "new")];
    for piece in pieces {
        let parts = piece.split(':').collect::<Vec<_>>();
        let event = match parts[0] {
            "n" => {
                let now = parts[1].parse::<u64>().unwrap();
                let timeout = parts[2].parse::<u64>().unwrap();
                now.checked_add(timeout).unwrap();
                iter.config.peer_timeout = std::time::Duration::from_millis(timeout);
                match iter.next(base.checked_add(std::time::Duration::from_millis(now)).unwrap()) {
                    super::PeersIterState::Waiting(Some(peer)) => format!("contact:{}", rank(&peer)),
                    super::PeersIterState::Waiting(None) => "waiting".into(),
                    super::PeersIterState::WaitingAtCapacity => "at_capacity".into(),
                    super::PeersIterState::Finished => "finished".into(),
                }
            },
            "s" => {
                let peer: usize = parts[1].parse().unwrap();
                let closer = indices(parts[2]);
                format!("success:{}", iter.on_success(universe[peer].preimage(), closer.into_iter().map(|i| *universe[i].preimage())))
            },
            "f" => {
                let peer: usize = parts[1].parse().unwrap();
                format!("failure:{}", iter.on_failure(universe[peer].preimage()))
            },
            "x" => { iter.finish(); "cancel".into() },
            "r" => "results".into(),
            command => panic!("unknown trace command {command}"),
        };
        events.push(snapshot(&iter, &event));
    }
    format!("[{}]", events.join(","))
}
