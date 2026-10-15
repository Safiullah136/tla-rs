// Runtime-only adapter. The proof is in libp2p_kad; this tests the rank/time
// representation against genuine upstream keys and Instants, not a second model.
use crate::{Lookup, PeerState, Poll};

pub fn run(args: &[String]) -> String {
    assert_eq!(args.len(), 6, "expected k alpha mode now timeout states");
    let k = args[0].parse::<usize>().unwrap();
    let alpha = args[1].parse::<usize>().unwrap();
    assert!(k > 0 && alpha > 0);
    let mode = args[2].as_str();
    assert!(matches!(mode, "iterating" | "stalled" | "finished"));
    let now = args[3].parse::<u64>().unwrap();
    let timeout = args[4].parse::<u64>().unwrap();
    now.checked_add(timeout).expect("tick deadline overflows u64");
    let peers = if args[5] == "-" { Vec::new() } else {
        args[5].split(',').map(|state| match state {
            "N" => PeerState::NotContacted,
            "U" => PeerState::Unresponsive,
            "S" => PeerState::Succeeded,
            "F" => PeerState::Failed,
            value if value.starts_with("W:") => PeerState::Waiting(value[2..].parse().unwrap()),
            _ => panic!("unknown peer state {state}"),
        }).collect()
    };
    let mut lookup = Lookup::from_snapshot(peers, k, alpha, mode == "stalled", mode == "finished");
    let poll = match lookup.next(now, timeout) {
        Poll::Contact(rank) => format!("contact:{rank}"),
        Poll::Waiting => "waiting".to_owned(),
        Poll::AtCapacity => "at_capacity".to_owned(),
        Poll::Finished => "finished".to_owned(),
    };
    let states = lookup.peers.iter().map(|peer| {
        let state = match peer {
            PeerState::NotContacted => "N".to_owned(),
            PeerState::Unresponsive => "U".to_owned(),
            PeerState::Succeeded => "S".to_owned(),
            PeerState::Failed => "F".to_owned(),
            PeerState::Waiting(deadline) => format!("W:{deadline}"),
        };
        format!("\"{state}\"")
    }).collect::<Vec<_>>().join(",");
    let mode = if lookup.finished { "finished" } else if lookup.stalled { "stalled" } else { "iterating" };
    format!("{{\"poll\":\"{poll}\",\"num_waiting\":{},\"finished\":{},\"mode\":\"{mode}\",\"states\":[{states}]}}",
        lookup.num_waiting, lookup.finished)
}
