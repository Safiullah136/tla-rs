// Executable observations of the actual upstream iterator, not a model algorithm.
// No network, random PeerId generation, sleeps, or wall-clock timeout races.
use current::{ClosestPeersIter, ClosestPeersIterConfig};
use kbucket::{Key, KeyBytes};
use std::time::Duration;
use web_time::Instant;

fn fixture(n: usize) -> (KeyBytes, Vec<Key<PeerId>>) {
    let target = KeyBytes::new(*b"ghost-log-refinement/libp2p-kad/target");
    let mut peers = (0..n).map(|i| {
        let mut digest = [0x5a; 32];
        digest[..8].copy_from_slice(&(i as u64).to_be_bytes());
        let hash = libp2p_core::multihash::Multihash::<64>::wrap(0x12, &digest).unwrap();
        Key::from(PeerId::from_multihash(hash).unwrap())
    }).collect::<Vec<_>>();
    peers.sort_unstable_by_key(|peer| peer.distance(&target));
    assert!(peers.windows(2).all(|pair| pair[0].distance(&target) < pair[1].distance(&target)));
    (target, peers)
}

fn lookup(k: usize, alpha: usize, target: KeyBytes, peers: &[Key<PeerId>]) -> ClosestPeersIter {
    ClosestPeersIter::with_config(ClosestPeersIterConfig {
        num_results: NonZeroUsize::new(k).unwrap(),
        parallelism: NonZeroUsize::new(alpha).unwrap(),
        peer_timeout: Duration::from_millis(10),
    }, target, peers.iter().copied())
}

fn contact(iter: &mut ClosestPeersIter, now: Instant, expected: &Key<PeerId>) {
    match iter.next(now) {
        PeersIterState::Waiting(Some(peer)) => assert_eq!(&*peer, expected.preimage()),
        other => panic!("expected Contact, got {other:?}"),
    }
    assert_eq!(iter.num_waiting(), iter.waiting().count());
}

fn succeed(iter: &mut ClosestPeersIter, peer: &Key<PeerId>) {
    assert!(iter.on_success(peer.preimage(), std::iter::empty()));
    assert_eq!(iter.num_waiting(), iter.waiting().count());
}

fn results(iter: ClosestPeersIter, expected: &[Key<PeerId>]) {
    assert_eq!(iter.into_result().collect::<Vec<_>>(),
        expected.iter().map(|key| *key.preimage()).collect::<Vec<_>>());
}

fn pending_blocks_completion() {
    let (target, peers) = fixture(3);
    let mut iter = lookup(2, 3, target, &peers);
    let now = Instant::now();
    for peer in &peers { contact(&mut iter, now, peer); }
    succeed(&mut iter, &peers[1]);
    succeed(&mut iter, &peers[2]);
    assert_eq!(iter.next(now), PeersIterState::Waiting(None));
    assert!(!iter.is_finished());
    assert!(iter.on_failure(peers[0].preimage()));
    assert_eq!(iter.next(now), PeersIterState::Finished);
    results(iter, &peers[1..]);
    println!("PASS pending-prefix: k=2; successes=[1,2], nearer waiting=[0] => Waiting; failure(0) => Finished [1,2]");
}

fn uncontacted_blocks_completion() {
    let (target, peers) = fixture(3);
    let mut iter = lookup(2, 2, target, &peers[1..]);
    let now = Instant::now();
    contact(&mut iter, now, &peers[1]);
    contact(&mut iter, now, &peers[2]);
    succeed(&mut iter, &peers[1]);
    assert!(iter.on_success(peers[2].preimage(), [*peers[0].preimage()]));
    contact(&mut iter, now, &peers[0]);
    assert!(!iter.is_finished());
    succeed(&mut iter, &peers[0]);
    assert_eq!(iter.next(now), PeersIterState::Finished);
    results(iter, &peers[..2]);
    println!("PASS uncontacted-prefix: successes=[1,2], newly discovered nearer=[0] => Contact(0), not Finished; result=[0,1]");
}

fn timeout_and_late_success() {
    let (target, peers) = fixture(2);
    let mut iter = lookup(2, 1, target, &peers);
    let now = Instant::now();
    contact(&mut iter, now, &peers[0]);
    // at_capacity is computed once, before the scan expires rank 0. It remains
    // true for this call, so one extra poll is needed to contact rank 1.
    assert_eq!(iter.next(now + Duration::from_millis(10)), PeersIterState::WaitingAtCapacity);
    assert_eq!(iter.num_waiting(), 0);
    assert!(!iter.is_waiting(peers[0].preimage()));
    contact(&mut iter, now + Duration::from_millis(10), &peers[1]);
    succeed(&mut iter, &peers[0]);
    assert_eq!(iter.num_waiting(), 1);
    succeed(&mut iter, &peers[1]);
    assert_eq!(iter.next(now + Duration::from_millis(10)), PeersIterState::Finished);
    results(iter, &peers);
    println!("PASS timeout/late-success: deadline=10, poll(10) => AtCapacity with waiting=0 (entry-time capacity); repoll => Contact(1); late success(0) accepted; result=[0,1]");
}

fn stalled_capacity(k: usize, alpha: usize) {
    let cap = k.max(alpha);
    let (target, peers) = fixture(alpha + cap + 1);
    let mut iter = lookup(k, alpha, target, &peers);
    let now = Instant::now();
    contact(&mut iter, now, &peers[0]);
    for peer in &peers[1..=alpha] {
        contact(&mut iter, now, peer);
        succeed(&mut iter, peer);
    }
    // alpha consecutive responses without new peers entered Stalled. Keeping
    // rank 0 pending prevents the existing successes from ending the query.
    for peer in &peers[alpha + 1..alpha + cap] { contact(&mut iter, now, peer); }
    assert_eq!(iter.num_waiting(), cap);
    assert_eq!(iter.next(now), PeersIterState::WaitingAtCapacity);
    assert!(!iter.is_finished());
    println!("PASS stalled-capacity: k={k}, alpha={alpha}, {alpha} no-progress responses => waiting={cap}=max(k,alpha), next=AtCapacity");
}

fn cancellation_is_not_normal_completion() {
    let (target, peers) = fixture(3);
    let mut iter = lookup(3, 2, target, &peers);
    let now = Instant::now();
    contact(&mut iter, now, &peers[0]);
    contact(&mut iter, now, &peers[1]);
    succeed(&mut iter, &peers[1]);
    iter.finish();
    assert_eq!(iter.next(now), PeersIterState::Finished);
    assert_eq!(iter.num_waiting(), 1);
    assert!(!iter.on_success(peers[0].preimage(), std::iter::empty()));
    results(iter, &peers[1..2]);
    println!("PASS cancellation-boundary: explicit finish with k=3, nearer pending=[0] => Finished, result=[1] (one < k); late callback rejected");
}

fn ordered_successes_and_exhaustion() {
    let (target, peers) = fixture(5);
    let mut iter = lookup(3, 5, target, &peers);
    let now = Instant::now();
    for peer in &peers { contact(&mut iter, now, peer); }
    assert!(iter.on_failure(peers[1].preimage()));
    assert!(iter.on_failure(peers[3].preimage()));
    for rank in [4, 2, 0] { succeed(&mut iter, &peers[rank]); }
    assert!(!iter.on_success(peers[1].preimage(), std::iter::empty()));
    assert_eq!(iter.next(now), PeersIterState::Finished);
    results(iter, &[peers[0], peers[2], peers[4]]);
    let mut exhausted = lookup(3, 1, target, &peers[..1]);
    contact(&mut exhausted, now, &peers[0]);
    assert!(exhausted.on_failure(peers[0].preimage()));
    assert_eq!(exhausted.next(now), PeersIterState::Finished);
    results(exhausted, &[]);
    println!("PASS ordered-results: success order=[4,2,0], failures=[1,3] => result=[0,2,4]; all-candidates-failed exhaustion => Finished []");
}

fn historical_progress_overwrite() {
    let (target, peers) = fixture(5);
    // Run authentic parent/fix source, not an invented operator mutation. The
    // original overwrite forgets the earlier nearer peer when the last is far.
    macro_rules! witness {
        ($module:ident, $now:expr, $stalled:expr) => {{
            let now = $now;
            let mut iter = $module::ClosestPeersIter::with_config(
                $module::ClosestPeersIterConfig {
                    num_results: NonZeroUsize::new(2).unwrap(),
                    parallelism: NonZeroUsize::new(1).unwrap(),
                    peer_timeout: Duration::from_secs(10),
                }, target, [peers[2], peers[3]]);
            assert!(matches!(iter.next(now), PeersIterState::Waiting(Some(peer)) if *peer == *peers[2].preimage()));
            assert!(iter.on_success(peers[2].preimage(), [*peers[0].preimage(), *peers[4].preimage()]));
            assert!(matches!(iter.next(now), PeersIterState::Waiting(Some(peer)) if *peer == *peers[0].preimage()));
            if $stalled {
                assert!(matches!(iter.next(now), PeersIterState::Waiting(Some(peer)) if *peer == *peers[3].preimage()));
                assert_eq!(iter.num_waiting(), 2);
            } else {
                assert_eq!(iter.next(now), PeersIterState::WaitingAtCapacity);
                assert_eq!(iter.num_waiting(), 1);
            }
            assert!(!iter.is_finished());
        }};
    }
    witness!(historical_before, instant::Instant::now(), true);
    witness!(historical_fixed, instant::Instant::now(), false);
    witness!(current, Instant::now(), false);
    println!("PASS historical-progress #4932: parent={HISTORY_PARENT}, fix={HISTORY_FIX}; response=[near,far] => parent waiting=2 (spurious Stalled), fix/current waiting=1 (Iterating)");
    println!("BOUNDARY historical witness: progress classification/capacity regression, NOT a Finished-safety counterexample; historical iterator sources use current real key/dependency types");
}

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.first().map(String::as_str) == Some("--snapshot") {
        println!("{}", current::run_snapshot(&args[1..]));
        return;
    }
    if args.as_slice() == ["--snapshots"] {
        use std::io::BufRead;
        for line in std::io::stdin().lock().lines() {
            let line = line.unwrap();
            let args = line.split_whitespace().map(str::to_owned).collect::<Vec<_>>();
            println!("{}", current::run_snapshot(&args));
        }
        return;
    }
    assert!(args.is_empty(), "usage: run.sh [--snapshot k alpha iterating|stalled|finished now_ms timeout_ms N,W:deadline,U,S,F | --snapshots]");
    println!("SOURCE rust-libp2p {SOURCE_PIN} protocols/kad/src/query/peers/closest.rs sha256={SOURCE_SHA256}");
    pending_blocks_completion();
    uncontacted_blocks_completion();
    timeout_and_late_success();
    stalled_capacity(4, 2);
    stalled_capacity(2, 4);
    cancellation_is_not_normal_completion();
    ordered_successes_and_exhaustion();
    historical_progress_overwrite();
    println!("PASS upstream iterator witnesses; BOUNDARY finite deterministic observations, not a whole-DHT proof, callback refinement proof, or network/liveness test");
}
