// Access-only adapter appended inside the pinned query/peers/fixed.rs.
// Input: alpha:seed-ranks|n|s:rank|f:rank|x|r. '-' is an empty rank list.
// Hash-map entries and result sets are canonicalized only for observation.
pub(crate) fn refinement_fixed_trace(line: &str) -> String {
    let (_, universe) = crate::refinement_fixture();
    let mut pieces = line.split('|');
    let header = pieces.next().unwrap().split(':').collect::<Vec<_>>();
    let parallelism = std::num::NonZeroUsize::new(header[0].parse().unwrap()).unwrap();
    let indices = |text: &str| -> Vec<usize> {
        if text == "-" || text.is_empty() { vec![] }
        else { text.split(',').map(|x| x.parse().unwrap()).collect() }
    };
    let seeds = indices(header[1]);
    let mut iter = FixedPeersIter::new(seeds.iter().map(|&i| *universe[i].preimage()), parallelism);
    let rank = |peer: &libp2p_identity::PeerId| universe.iter().position(|key| key.preimage() == peer).unwrap();
    let snapshot = |iter: &FixedPeersIter, event: &str| -> String {
        let mut peers = iter.peers.iter().map(|(peer, state)| (rank(peer), match state {
            PeerState::Waiting => "W", PeerState::Failed => "F", PeerState::Succeeded => "S",
        })).collect::<Vec<_>>();
        peers.sort_unstable_by_key(|entry| entry.0);
        let peers = peers.into_iter().map(|(peer, state)| format!("[{peer},\"{state}\"]"))
            .collect::<Vec<_>>().join(",");
        let backlog = iter.iter.as_slice().iter().map(rank).collect::<Vec<_>>();
        let cursor = seeds.len() - iter.iter.len();
        let waiting = match iter.state {
            State::Waiting { num_waiting } => num_waiting.to_string(),
            State::Finished => "null".into(),
        };
        // Clone only the representation: the unmodified into_result body runs.
        let result_copy = FixedPeersIter {
            parallelism: iter.parallelism,
            peers: iter.peers.clone(),
            iter: iter.iter.clone(),
            state: match iter.state {
                State::Waiting { num_waiting } => State::Waiting { num_waiting },
                State::Finished => State::Finished,
            },
        };
        let mut results = result_copy.into_result().map(|peer| rank(&peer)).collect::<Vec<_>>();
        results.sort_unstable();
        format!("{{\"event\":\"{event}\",\"parallelism\":{},\"backlog\":{backlog:?},\"cursor\":{cursor},\"peers\":[{peers}],\"waiting\":{waiting},\"finished\":{},\"results\":{results:?}}}", iter.parallelism.get(), iter.is_finished())
    };
    let mut events = vec![snapshot(&iter, "new")];
    for piece in pieces {
        let parts = piece.split(':').collect::<Vec<_>>();
        let event = match parts[0] {
            "n" => match iter.next() {
                super::PeersIterState::Waiting(Some(peer)) => format!("contact:{}", rank(&peer)),
                super::PeersIterState::Waiting(None) => "waiting".into(),
                super::PeersIterState::WaitingAtCapacity => "at_capacity".into(),
                super::PeersIterState::Finished => "finished".into(),
            },
            "s" => {
                let peer: usize = parts[1].parse().unwrap();
                format!("success:{}", iter.on_success(universe[peer].preimage()))
            },
            "f" => {
                let peer: usize = parts[1].parse().unwrap();
                format!("failure:{}", iter.on_failure(universe[peer].preimage()))
            },
            "x" => { iter.finish(); "cancel".into() },
            "r" => "results".into(),
            command => panic!("unknown fixed trace command {command}"),
        };
        events.push(snapshot(&iter, &event));
    }
    format!("[{}]", events.join(","))
}
