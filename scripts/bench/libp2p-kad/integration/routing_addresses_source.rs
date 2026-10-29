// Appended to addresses.rs. Exercises the actual Addresses implementation.
pub(crate) fn refinement_addresses_witness() {
    let peer = libp2p_identity::PeerId::from_bytes(&[0, 1, 7]).expect("identity multihash");
    let a: Multiaddr = format!("/ip4/127.0.0.1/tcp/1001/p2p/{peer}").parse().unwrap();
    let b: Multiaddr = format!("/ip4/127.0.0.1/tcp/1002/p2p/{peer}").parse().unwrap();
    let mut addresses = Addresses::new(a.clone());
    assert!(addresses.insert(b.clone()));
    assert!(addresses.replace(&a, &b));
    let snapshot = addresses.clone().into_vec();
    println!("routing-address-replace {:?}", snapshot);
    assert_eq!(snapshot.len(), if crate::REFINEMENT_CORRECTED { 1 } else { 2 });
    assert!(snapshot.iter().all(|addr| *addr == b));
    assert_eq!(addresses.remove(&b).is_err(), crate::REFINEMENT_CORRECTED);
    assert_eq!(addresses.len(), 1);
}
