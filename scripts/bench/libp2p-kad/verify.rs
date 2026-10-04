#![allow(dead_code, unused_imports)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
#[path = "../../../src/ports/libp2p_kad/mod.rs"]
mod libp2p_kad;
use libp2p_kad::closest::{Lookup, Poll};
use libp2p_kad::model::PeerState;
use vstd::prelude::*;
mod port_snapshot;
mod port_lifecycle;
mod port_composed;
mod port_routing;
mod port_records;
mod port_phases;
mod port_responses;
mod port_progress;
mod port_storage;
mod port_expiry;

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
    if args.as_slice() == ["--records"] {
        port_records::run();
        return;
    }
    if args.as_slice() == ["--storage"] {
        port_storage::run();
        return;
    }
    if args.len() == 1 && matches!(args[0].as_str(), "--routing-traces" | "--routing-geometry-traces" | "--expiry") {
        use std::io::{BufRead, Write};
        let mut output = std::io::BufWriter::new(std::io::stdout().lock());
        for line in std::io::stdin().lock().lines() {
            let line = line.unwrap();
            let result = match args[0].as_str() {
                "--routing-traces" => port_routing::run(&line),
                "--routing-geometry-traces" => port_routing::geometry(&line),
                _ => port_expiry::trace(&line),
            };
            writeln!(output, "{result:?}").unwrap();
        }
        return;
    }
    if args.len() == 1 && matches!(args[0].as_str(), "--closest-traces" | "--fixed-traces" | "--disjoint-traces") {
        let mode = args[0].as_str();
        use std::io::{BufRead, Write};
        let mut output = std::io::BufWriter::new(std::io::stdout().lock());
        for line in std::io::stdin().lock().lines() {
            let line = line.unwrap();
            let result = match mode {
                "--fixed-traces" => port_composed::run_fixed(&line),
                "--disjoint-traces" => port_composed::run_disjoint(&line),
                _ => port_lifecycle::run(&line),
            };
            writeln!(output, "{result}").unwrap();
        }
        return;
    }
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
    port_phases::run();
    port_responses::run();
    port_progress::run();
    port_expiry::run();
    println!("verified lookup scan smoke: timeout -> cached capacity -> contact -> wait -> normal completion");
}
