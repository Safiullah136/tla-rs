use crate::libp2p_kad::{
    closest::{Lookup, Poll},
    disjoint::{Disjoint, DisjointPoll, Response},
    fixed::{Fixed, Status},
    model::{Distance, PeerState},
};
use std::sync::LazyLock;

static DISTANCES: LazyLock<Vec<Distance>> = LazyLock::new(|| {
    std::env::var("KAD_DISTANCES").expect("real upstream hash/XOR fixture required")
        .split(';').map(|key| {
            let words = key.split(',').map(|word| word.parse::<u64>().unwrap()).collect::<Vec<_>>();
            Distance { words: words.try_into().unwrap() }
        }).collect()
});

fn indices(text: &str) -> Vec<usize> {
    if text == "-" || text.is_empty() { vec![] }
    else { text.split(',').map(|x| x.parse().unwrap()).collect() }
}

fn rank(key: &Distance) -> usize {
    DISTANCES.iter().position(|known| known == key).unwrap()
}

fn fixed_snapshot(iter: &Fixed, event: &str) -> String {
    let mut peers = iter.peers.iter().map(|entry| (rank(&entry.key), match entry.status {
        Status::Waiting => "W", Status::Failed => "F", Status::Succeeded => "S",
    })).collect::<Vec<_>>();
    peers.sort_unstable_by_key(|entry| entry.0);
    let peers = peers.into_iter().map(|(peer, state)| format!("[{peer},\"{state}\"]"))
        .collect::<Vec<_>>().join(",");
    let backlog = iter.backlog[iter.cursor..].iter().map(rank).collect::<Vec<_>>();
    // Upstream's Finished variant erases its counter; the port retains it only
    // as latent representation state, so it is not an observable waiting count.
    let waiting = if iter.finished { "null".into() } else { iter.num_waiting.to_string() };
    let mut results = iter.results().iter().map(rank).collect::<Vec<_>>();
    results.sort_unstable();
    format!("{{\"event\":\"{event}\",\"parallelism\":{},\"backlog\":{backlog:?},\"cursor\":{},\"peers\":[{peers}],\"waiting\":{waiting},\"finished\":{},\"results\":{results:?}}}", iter.parallelism, iter.cursor, iter.is_finished())
}

/// alpha:seed-ranks|n|s:rank|f:rank|x|r; '-' denotes an empty list.
pub fn run_fixed(line: &str) -> String {
    let mut pieces = line.split('|');
    let header = pieces.next().unwrap().split(':').collect::<Vec<_>>();
    let parallelism = header[0].parse::<usize>().unwrap();
    assert!(parallelism > 0);
    let seeds = indices(header[1]).into_iter().map(|i| DISTANCES[i]).collect();
    let mut iter = Fixed::new(seeds, parallelism);
    let mut events = vec![fixed_snapshot(&iter, "new")];
    for piece in pieces {
        let parts = piece.split(':').collect::<Vec<_>>();
        let event = match parts[0] {
            "n" => match iter.next() {
                Poll::Contact(index) => format!("contact:{}", rank(&iter.backlog[index])),
                Poll::Waiting => "waiting".into(),
                Poll::AtCapacity => "at_capacity".into(),
                Poll::Finished => "finished".into(),
            },
            "s" => {
                let peer: usize = parts[1].parse().unwrap();
                format!("success:{}", iter.on_success(DISTANCES[peer]))
            },
            "f" => {
                let peer: usize = parts[1].parse().unwrap();
                format!("failure:{}", iter.on_failure(DISTANCES[peer]))
            },
            "x" => { iter.finish(); "cancel".into() },
            "r" => "results".into(),
            command => panic!("unknown fixed trace command {command}"),
        };
        events.push(fixed_snapshot(&iter, &event));
    }
    format!("[{}]", events.join(","))
}

fn child_snapshot(child: &Lookup) -> String {
    let keys = child.keys.iter().map(rank).collect::<Vec<_>>();
    let states = child.peers.iter().map(|peer| match peer {
        PeerState::NotContacted => "\"N\"".to_string(),
        PeerState::Unresponsive => "\"U\"".to_string(),
        PeerState::Failed => "\"F\"".to_string(),
        PeerState::Succeeded => "\"S\"".to_string(),
        PeerState::Waiting(deadline) => format!("\"W:{deadline}\""),
    }).collect::<Vec<_>>().join(",");
    let mode = if child.finished { "F".to_string() } else if child.stalled { "S".to_string() }
        else { format!("I:{}", child.no_progress) };
    let results = child.results().iter().map(rank).collect::<Vec<_>>();
    format!("{{\"keys\":{keys:?},\"states\":[{states}],\"waiting\":{},\"mode\":\"{mode}\",\"results\":{results:?}}}", child.num_waiting)
}

fn disjoint_snapshot(iter: &Disjoint, event: &str) -> String {
    let children = iter.children.iter().map(child_snapshot).collect::<Vec<_>>().join(",");
    let mut contacts = iter.contacted_peers.iter().map(|entry| {
        (rank(&entry.key), entry.initiated_by, match entry.response {
            Response::Waiting => "W", Response::Succeeded => "S", Response::Failed => "F",
        })
    }).collect::<Vec<_>>();
    contacts.sort_unstable_by_key(|entry| entry.0);
    let contacts = contacts.into_iter().map(|(peer, owner, response)| format!("[{peer},{owner},\"{response}\"]"))
        .collect::<Vec<_>>().join(",");
    let results = iter.results().iter().map(rank).collect::<Vec<_>>();
    format!("{{\"event\":\"{event}\",\"children\":[{children}],\"contacts\":[{contacts}],\"next_path\":{},\"finished\":{},\"results\":{results:?}}}", iter.next_path, iter.is_finished())
}

/// k:alpha:seeds|n:now:timeout|s:rank:closer|f:rank|p:ranks|x|r.
pub fn run_disjoint(line: &str) -> String {
    let mut pieces = line.split('|');
    let header = pieces.next().unwrap().split(':').collect::<Vec<_>>();
    let k = header[0].parse::<usize>().unwrap();
    let alpha = header[1].parse::<usize>().unwrap();
    assert!(k > 0 && alpha > 0);
    let seeds = indices(header[2]).into_iter().map(|i| DISTANCES[i]).collect();
    let mut iter = Disjoint::with_config(seeds, k, alpha);
    let mut events = vec![disjoint_snapshot(&iter, "new")];
    for piece in pieces {
        let parts = piece.split(':').collect::<Vec<_>>();
        let event = match parts[0] {
            "n" => {
                let now = parts[1].parse::<u64>().unwrap();
                let timeout = parts[2].parse::<u64>().unwrap();
                now.checked_add(timeout).unwrap();
                match iter.next(now, timeout) {
                    DisjointPoll::Contact(peer) => format!("contact:{}", rank(&peer)),
                    DisjointPoll::Waiting => "waiting".into(),
                    DisjointPoll::AtCapacity => "at_capacity".into(),
                    DisjointPoll::Finished => "finished".into(),
                }
            },
            "s" => {
                let peer: usize = parts[1].parse().unwrap();
                let closer = indices(parts[2]).into_iter().map(|i| DISTANCES[i]).collect();
                format!("success:{}", iter.on_success(DISTANCES[peer], &closer))
            },
            "f" => {
                let peer: usize = parts[1].parse().unwrap();
                format!("failure:{}", iter.on_failure(DISTANCES[peer]))
            },
            "p" => {
                let peers = indices(parts[1]).into_iter().map(|i| DISTANCES[i]).collect();
                format!("finish_paths:{}", iter.finish_paths(&peers))
            },
            "x" => { iter.finish(); "cancel".into() },
            "r" => "results".into(),
            command => panic!("unknown disjoint trace command {command}"),
        };
        events.push(disjoint_snapshot(&iter, &event));
    }
    format!("[{}]", events.join(","))
}
