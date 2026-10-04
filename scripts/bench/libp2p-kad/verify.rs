#![allow(dead_code, unused_imports)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
#[path = "../../../src/ports/libp2p_kad/mod.rs"]
mod libp2p_kad;
use libp2p_kad::closest::{Lookup, Poll};
use libp2p_kad::model::PeerState;
use vstd::prelude::*;
mod port_snapshot;

fn smoke() {
    let mut peers = Vec::new();
    peers.push(PeerState::Waiting(10));
    peers.push(PeerState::NotContacted);
    peers.push(PeerState::Succeeded);
    let mut lookup = Lookup::from_snapshot(peers, 1, 1, false, false);
    // Cached capacity survives the timeout; the next call can use the freed slot.
    let first = lookup.next(10, 5);
    assert_eq!(first, Poll::AtCapacity);
    let second = lookup.next(10, 5);
    assert_eq!(second, Poll::Contact(1));
    let third = lookup.next(14, 5);
    assert_eq!(third, Poll::AtCapacity);
    let fourth = lookup.next(15, 5);
    assert_eq!(fourth, Poll::Finished);
}

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.first().map(String::as_str) == Some("--snapshot") {
        println!("{}", port_snapshot::run(&args[1..]));
        return;
    }
    if args.as_slice() == ["--snapshots"] {
        use std::io::BufRead;
        for line in std::io::stdin().lock().lines() {
            let args = line.unwrap().split_whitespace().map(str::to_owned).collect::<Vec<_>>();
            println!("{}", port_snapshot::run(&args));
        }
        return;
    }
    assert!(args.is_empty(), "unknown harness arguments");
    smoke();
    println!("verified lookup scan smoke: timeout -> cached capacity -> contact -> wait -> normal completion");
}
