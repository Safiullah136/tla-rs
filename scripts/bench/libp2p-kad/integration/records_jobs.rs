// Access-only witness appended to jobs.rs. Running state is the real job's
// collected snapshot, made deterministic to select the interleaving under test.
pub(crate) fn refinement_record_jobs() {
    use crate::record::store::MemoryStore;
    let local = crate::refinement_records::peer(1);
    let now = Instant::now();
    let key = record::Key::new(&b"snapshot");
    let mut old = Record::new(key.clone(), vec![1]);
    old.expires = Some(now);
    let mut fresh = Record::new(key.clone(), vec![2]);
    fresh.expires = Some(now + Duration::from_secs(60));
    let mut store = MemoryStore::new(local);
    store.put(old.clone()).unwrap();
    let snapshot = store.records().map(|r| r.into_owned()).collect::<Vec<_>>();
    let mut job = PutRecordJob::new(local, Duration::from_secs(60), None, None);
    job.inner.state = PeriodicJobState::Running(snapshot.into_iter());
    store.put(fresh.clone()).unwrap();
    let mut cx = Context::from_waker(std::task::Waker::noop());
    let emitted = job.poll(&mut cx, &mut store, now);
    let replacement_survives = store.get(&key).is_some();
    println!("RECORD_JOB stale_expired_snapshot: replacement_survives={replacement_survives} emitted={}", emitted.is_ready());
    assert_eq!(replacement_survives, crate::REFINEMENT_CORRECTED);

    let mut old = ProviderRecord::new(key.clone(), local, vec![]);
    old.expires = Some(now);
    store.add_provider(old).unwrap();
    let snapshot = store.provided().map(|r| r.into_owned()).collect::<Vec<_>>();
    let mut job = AddProviderJob::new(Duration::from_secs(60));
    job.inner.state = PeriodicJobState::Running(snapshot.into_iter());
    store.add_provider(ProviderRecord::new(key.clone(), local, vec![])).unwrap();
    let emitted = job.poll(&mut cx, &mut store, now);
    let replacement_survives = store.provided().next().is_some();
    println!("PROVIDER_JOB stale_expired_snapshot: replacement_survives={replacement_survives} emitted={}", emitted.is_ready());
    assert_eq!(replacement_survives, crate::REFINEMENT_CORRECTED);

    store.add_provider(ProviderRecord::new(key.clone(), local, vec![])).unwrap();
    let snapshot = store.provided().map(|r| r.into_owned()).collect::<Vec<_>>();
    let mut job = AddProviderJob::new(Duration::from_secs(60));
    job.inner.state = PeriodicJobState::Running(snapshot.into_iter());
    store.remove_provider(&key, &local);
    let stopped_emitted = job.poll(&mut cx, &mut store, now).is_ready();
    println!("PROVIDER_JOB stopped_after_snapshot: emitted={stopped_emitted}; not_remote_revocation");
    assert_eq!(stopped_emitted, !crate::REFINEMENT_CORRECTED);

    let before = ProviderRecord::new(key.clone(), local, vec!["/memory/77".parse().unwrap()]);
    store.add_provider(before).unwrap();
    let snapshot = store.provided().map(|r| r.into_owned()).collect::<Vec<_>>();
    let mut job = AddProviderJob::new(Duration::from_secs(60));
    job.inner.state = PeriodicJobState::Running(snapshot.into_iter());
    let after = ProviderRecord::new(key.clone(), local, vec!["/memory/88".parse().unwrap()]);
    let expected_addresses = crate::refinement_records::encode_addresses(&after.addresses);
    store.add_provider(after).unwrap();
    let stale_address_emitted = job.poll(&mut cx, &mut store, now).is_ready();
    assert_eq!(stale_address_emitted, !crate::REFINEMENT_CORRECTED);
    assert_eq!(crate::refinement_records::encode_addresses(&store.provided().next().unwrap().addresses), expected_addresses);
    println!("PROVIDER_JOB replaced_addresses: stale_emitted={stale_address_emitted}");
}
