use crate::libp2p_kad::{closest::{Lookup, Poll}, model::{Distance, PeerState}};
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

fn snapshot(iter: &Lookup, event: &str) -> String {
    let keys = iter.keys.iter().map(rank).collect::<Vec<_>>();
    let states = iter.peers.iter().map(|peer| match peer {
        PeerState::NotContacted => "\"N\"".to_string(),
        PeerState::Unresponsive => "\"U\"".to_string(),
        PeerState::Failed => "\"F\"".to_string(),
        PeerState::Succeeded => "\"S\"".to_string(),
        PeerState::Waiting(deadline) => format!("\"W:{deadline}\""),
    }).collect::<Vec<_>>().join(",");
    let mode = if iter.finished { "F".to_string() } else if iter.stalled { "S".to_string() }
        else { format!("I:{}", iter.no_progress) };
    let results = iter.results().iter().map(rank).collect::<Vec<_>>();
    format!("{{\"event\":\"{event}\",\"keys\":{keys:?},\"states\":[{states}],\"waiting\":{},\"mode\":\"{mode}\",\"results\":{results:?}}}", iter.num_waiting)
}

pub fn run(line: &str) -> String {
    let mut pieces = line.split('|');
    let header = pieces.next().unwrap().split(':').collect::<Vec<_>>();
    let k = header[0].parse::<usize>().unwrap();
    let alpha = header[1].parse::<usize>().unwrap();
    let seeds = indices(header[2]).into_iter().map(|i| DISTANCES[i]).collect();
    let mut iter = Lookup::with_config(seeds, k, alpha);
    let mut events = vec![snapshot(&iter, "new")];
    for piece in pieces {
        let parts = piece.split(':').collect::<Vec<_>>();
        let event = match parts[0] {
            "n" => {
                let now = parts[1].parse::<u64>().unwrap();
                let timeout = parts[2].parse::<u64>().unwrap();
                now.checked_add(timeout).unwrap();
                match iter.next(now, timeout) {
                    Poll::Contact(i) => format!("contact:{}", rank(&iter.keys[i])),
                    Poll::Waiting => "waiting".into(),
                    Poll::AtCapacity => "at_capacity".into(),
                    Poll::Finished => "finished".into(),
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
            "x" => { iter.finish(); "cancel".into() },
            "r" => "results".into(),
            command => panic!("unknown trace command {command}"),
        };
        events.push(snapshot(&iter, &event));
    }
    format!("[{}]", events.join(","))
}
