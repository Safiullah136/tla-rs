// Access-only introspection appended to behaviour.rs. These are real public
// put_record calls and their real QueryInfo, not substitute quorum functions.
pub(crate) fn refinement_record_denominators() {
    let local = crate::refinement_records::peer(1);
    let remote = crate::refinement_records::peer(2);
    let mut config = Config::new(crate::PROTOCOL_NAME);
    config.set_replication_factor(NonZeroUsize::new(7).unwrap());
    config.set_replication_interval(None).set_publication_interval(None)
        .set_provider_publication_interval(None).set_periodic_bootstrap_interval(None);
    let mut node = Behaviour::with_config(local, store::MemoryStore::new(local), config);
    let key = record::Key::new(&b"quorum-denominator");
    let id = node.put_record(Record::new(key.clone(), vec![1]), Quorum::Majority).unwrap();
    let ordinary = match &node.queries.get(&id).unwrap().info {
        QueryInfo::PutRecord { quorum, .. } => quorum.get(), _ => unreachable!(),
    };
    assert_eq!(ordinary, 4);
    println!("RECORD_QUORUM ordinary_replication_factor=7 required={ordinary} reachable=0");
    let id = node.put_record_to(Record::new(key.clone(), vec![2]), vec![remote, remote].into_iter(), Quorum::All);
    let duplicate = match &node.queries.get(&id).unwrap().info {
        QueryInfo::PutRecord { quorum, .. } => quorum.get(), _ => unreachable!(),
    };
    assert_eq!(duplicate, if crate::REFINEMENT_CORRECTED { 1 } else { 2 });
    assert_eq!(node.store.get(&key).unwrap().value, vec![1]);
    println!("RECORD_QUORUM custom_destinations=2 distinct=1 required={duplicate} local_store_unchanged=true");
    let id = node.put_record_to(Record::new(key, vec![3]), Vec::new().into_iter(), Quorum::All);
    let empty = match &node.queries.get(&id).unwrap().info {
        QueryInfo::PutRecord { quorum, .. } => quorum.get(), _ => unreachable!(),
    };
    assert_eq!(empty, 1);
    println!("RECORD_QUORUM custom_destinations=0 required={empty}");
}
