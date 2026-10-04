// Access-only adapter appended inside the pinned closest/disjoint.rs.
// Input: k:alpha:seeds|n:now:timeout|s:rank:closer|f:rank|p:ranks|x|r.
// '-' is an empty rank list. All times are milliseconds relative to one base.
pub(crate) fn refinement_disjoint_trace(line: &str) -> String {
    let (target, universe) = crate::refinement_fixture();
    let mut pieces = line.split('|');
    let header = pieces.next().unwrap().split(':').collect::<Vec<_>>();
    let k = header[0].parse::<usize>().unwrap();
    let alpha = header[1].parse::<usize>().unwrap();
    let indices = |text: &str| -> Vec<usize> {
        if text == "-" || text.is_empty() { vec![] }
        else { text.split(',').map(|x| x.parse().unwrap()).collect() }
    };
    let mut iter = ClosestDisjointPeersIter::with_config(ClosestPeersIterConfig {
        num_results: std::num::NonZeroUsize::new(k).unwrap(),
        parallelism: std::num::NonZeroUsize::new(alpha).unwrap(),
        peer_timeout: std::time::Duration::from_millis(5),
    }, *target, indices(header[2]).into_iter().map(|i| universe[i]));
    let base = web_time::Instant::now();
    let rank = |peer: &libp2p_identity::PeerId| universe.iter().position(|key| key.preimage() == peer).unwrap();
    let child_snapshot = |child: &ClosestPeersIter| -> String {
        let keys = child.closest_peers.values().map(|peer| rank(peer.key.preimage())).collect::<Vec<_>>();
        let states = child.closest_peers.values().map(|peer| match peer.state {
            super::PeerState::NotContacted => "\"N\"".to_string(),
            super::PeerState::Unresponsive => "\"U\"".to_string(),
            super::PeerState::Failed => "\"F\"".to_string(),
            super::PeerState::Succeeded => "\"S\"".to_string(),
            super::PeerState::Waiting(deadline) => format!("\"W:{}\"", deadline.duration_since(base).as_millis()),
        }).collect::<Vec<_>>().join(",");
        let mode = match child.state {
            super::State::Iterating { no_progress } => format!("I:{no_progress}"),
            super::State::Stalled => "S".into(),
            super::State::Finished => "F".into(),
        };
        let results = child.clone().into_result().map(|peer| rank(&peer)).collect::<Vec<_>>();
        format!("{{\"keys\":{keys:?},\"states\":[{states}],\"waiting\":{},\"mode\":\"{mode}\",\"results\":{results:?}}}", child.num_waiting)
    };
    let snapshot = |iter: &ClosestDisjointPeersIter, event: &str| -> String {
        let children = iter.iters.iter().map(&child_snapshot).collect::<Vec<_>>().join(",");
        let mut contacts = iter.contacted_peers.iter().map(|(peer, state)| {
            (rank(peer), state.initiated_by.0, match state.response {
                ResponseState::Waiting => "W", ResponseState::Succeeded => "S", ResponseState::Failed => "F",
            })
        }).collect::<Vec<_>>();
        contacts.sort_unstable_by_key(|entry| entry.0);
        let contacts = contacts.into_iter().map(|(peer, owner, response)| format!("[{peer},{owner},\"{response}\"]"))
            .collect::<Vec<_>>().join(",");
        let next_path = iter.iter_order.clone().next().unwrap().0;
        // A representation clone runs the original composite into_result and
        // original ResultIter fold, rather than a replacement merge algorithm.
        let result_copy = ClosestDisjointPeersIter {
            target: iter.target,
            iters: iter.iters.clone(),
            iter_order: iter.iter_order.clone(),
            contacted_peers: iter.contacted_peers.iter().map(|(peer, state)| (*peer, PeerState {
                initiated_by: state.initiated_by,
                response: match state.response {
                    ResponseState::Waiting => ResponseState::Waiting,
                    ResponseState::Succeeded => ResponseState::Succeeded,
                    ResponseState::Failed => ResponseState::Failed,
                },
            })).collect(),
        };
        let results = result_copy.into_result().map(|peer| rank(&peer)).collect::<Vec<_>>();
        format!("{{\"event\":\"{event}\",\"children\":[{children}],\"contacts\":[{contacts}],\"next_path\":{next_path},\"finished\":{},\"results\":{results:?}}}", iter.is_finished())
    };
    let mut events = vec![snapshot(&iter, "new")];
    for piece in pieces {
        let parts = piece.split(':').collect::<Vec<_>>();
        let event = match parts[0] {
            "n" => {
                let now = parts[1].parse::<u64>().unwrap();
                let timeout = parts[2].parse::<u64>().unwrap();
                now.checked_add(timeout).unwrap();
                for child in &mut iter.iters {
                    child.config.peer_timeout = std::time::Duration::from_millis(timeout);
                }
                match iter.next(base.checked_add(std::time::Duration::from_millis(now)).unwrap()) {
                    super::super::PeersIterState::Waiting(Some(peer)) => format!("contact:{}", rank(&peer)),
                    super::super::PeersIterState::Waiting(None) => "waiting".into(),
                    super::super::PeersIterState::WaitingAtCapacity => "at_capacity".into(),
                    super::super::PeersIterState::Finished => "finished".into(),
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
            "p" => {
                let peers = indices(parts[1]);
                format!("finish_paths:{}", iter.finish_paths(peers.into_iter().map(|i| universe[i].preimage())))
            },
            "x" => { iter.finish(); "cancel".into() },
            "r" => "results".into(),
            command => panic!("unknown disjoint trace command {command}"),
        };
        events.push(snapshot(&iter, &event));
    }
    format!("[{}]", events.join(","))
}
