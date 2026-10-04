//! Compiled-port smoke: only the real proof-backed Lookup performs lookup.
//! This deterministic live fixture uses precomputed target-relative distances;
//! hashing/transport are host inputs, not a second lookup implementation.
use crate::libp2p_kad::{closest::{Lookup, Poll}, model::{Distance, PeerState}};
use std::collections::VecDeque;

fn key(value: u64) -> Distance { Distance { words: [0, 0, 0, value] } }

fn referrals(peer: Distance) -> Vec<Distance> {
    let values: &[u64] = match peer.words[3] {
        60 => &[20],
        50 => &[30, 40],
        40 => &[10],
        30 => &[10],
        20 => &[5, 10],
        10 => &[5],
        5 => &[],
        _ => panic!("peer outside the stable live universe"),
    };
    values.iter().copied().map(key).collect()
}

pub fn run() {
    const WORLD: [u64; 7] = [5, 10, 20, 30, 40, 50, 60];
    const B: usize = 3;
    const LIMIT: usize = B * (2 * WORLD.len() + 1);
    // Check the explicit k-navigable cut on this small fixture, not merely
    // connectivity: all seed-containing cuts missing [5,10] have an outgoing
    // referral from one of their nearest two identities.
    for mask in 0usize..(1usize << WORLD.len()) {
        if mask & (1 << 5) == 0 || mask & (1 << 6) == 0 || mask & 3 == 3 { continue; }
        let known = WORLD.iter().enumerate().filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, value)| key(*value)).collect::<Vec<_>>();
        assert!(known.iter().take(2).any(|peer|
            referrals(*peer).iter().any(|neighbor| !known.contains(neighbor))));
    }

    let mut lookup = Lookup::with_config(vec![key(50), key(60)], 2, 2);
    let mut pending = VecDeque::<(Distance, usize)>::new();
    let mut contacted = Vec::new();
    let mut accepted = Vec::new();
    let mut host_steps = 0usize;
    let mut poll_calls = 0usize;
    let mut waits = 0usize;
    let mut moved = 0usize;
    let mut last_progress = 0usize;
    let mut finished = false;

    // Poll until the actual iterator waits, then deliver one oldest outstanding
    // response. All timeouts are beyond the entire bounded run. A wait is a
    // genuine public-next no-write step, not a fabricated semantic action.
    while host_steps < LIMIT {
        host_steps += 1;
        poll_calls += 1;
        let before = (lookup.keys.clone(), lookup.peers.clone(), lookup.num_waiting,
            lookup.finished, lookup.stalled, lookup.no_progress);
        match lookup.next(host_steps as u64, 1000) {
            Poll::Contact(index) => {
                let peer = lookup.keys[index];
                assert!(WORLD.contains(&peer.words[3]));
                assert!(!contacted.contains(&peer), "stable identity recontacted after rank movement");
                contacted.push(peer);
                pending.push_back((peer, index));
                assert!(host_steps - last_progress <= B);
                last_progress = host_steps;
            },
            Poll::Waiting | Poll::AtCapacity => {
                waits += 1;
                assert_eq!(before, (lookup.keys.clone(), lookup.peers.clone(), lookup.num_waiting,
                    lookup.finished, lookup.stalled, lookup.no_progress));
                let (peer, old_rank) = pending.pop_front().expect("live unfinished lookup must have work");
                let rank = lookup.keys.iter().position(|known| *known == peer).unwrap();
                if rank != old_rank { moved += 1; }
                assert!(matches!(lookup.peers[rank], PeerState::Waiting(_)));
                host_steps += 1;
                assert!(host_steps <= LIMIT);
                assert!(lookup.on_success(peer, &referrals(peer)));
                assert!(!accepted.contains(&peer));
                accepted.push(peer);
                assert!(host_steps - last_progress <= B);
                last_progress = host_steps;
            },
            Poll::Finished => {
                assert!(host_steps - last_progress <= B);
                assert!(lookup.finished);
                finished = true;
                break;
            },
        }
    }
    assert!(finished, "deterministic fair schedule exceeded the derived host bound");
    assert_eq!(lookup.results(), vec![key(5), key(10)]);
    assert!(lookup.keys.contains(&key(30)) && lookup.keys.contains(&key(20)));
    assert!(contacted.contains(&key(50)) && contacted.contains(&key(60)));
    assert!(contacted.contains(&key(20)) && contacted.contains(&key(5)));
    assert!(waits > 0 && moved > 0, "fixture must exercise no-write waits and stable callback identities");
    assert!(contacted.len() <= WORLD.len());
    assert!(accepted.len() <= contacted.len());
    assert!(contacted.len() + accepted.len() + 1 <= 2 * WORLD.len() + 1);
    assert!(host_steps <= LIMIT && poll_calls <= LIMIT);
    // A finished poll is another no-write stutter, not a second Complete.
    assert!(matches!(lookup.next(host_steps as u64, 1000), Poll::Finished));
    // Public cancellation is a distinct API and intentionally NOT used here.
    println!("progress smoke: exact nearest [5,10], {} contacts, {} accepted responses, {} polls, {} host steps, {} waits, {} rank-shift callbacks",
        contacted.len(), accepted.len(), poll_calls, host_steps, waits, moved);
}
