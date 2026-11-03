
// [TiKV perf fork, sched] TiKV's latch tests (v8.5.8 src/storage/txn/latch.rs `mod tests`), run against the port's
// concurrent latches: `Latches` below is TiKV's latch API over `CLatches` (the ghost arguments erased in this build);
// the tests' bodies are TiKV's but for `lock_latch(h)`, which becomes `with_latch(h, ..)` over the slot's lock.
#[cfg(test)]
mod fork_tests {
    use std::iter::once;

    use super::*;
    use super::super::sched_ghost::{AcqClient, RelClient};

    struct Latches {
        c: CLatches,
        size: usize,
    }

    impl Latches {
        fn new(size: usize) -> Self {
            let (c, _auths) = CLatches::new(size, Tracked::assume_new());
            let size = c.size;
            Latches { c, size }
        }

        fn acquire(&self, lock: &mut Lock, who: u64) -> bool {
            self.c.acquire::<AcqClient<'_>>(lock, who, Tracked::assume_new(), Tracked::assume_new())
        }

        fn release(&self, lock: &Lock, who: u64, keep: Option<(u64, &Lock)>) -> Vec<u64> {
            self.c.release::<RelClient<'_>>(lock, who, keep, Tracked::assume_new(), Tracked::assume_new())
        }

        fn with_latch<R>(&self, hash: u64, f: impl FnOnce(&Latch) -> R) -> R {
            let (cell, handle) = self.c.slots[self.c.slot_index(hash)].acquire_write();
            let r = f(&cell.latch);
            handle.release_write(cell);
            r
        }
    }

    #[test]
    fn test_wakeup() {
        let latches = Latches::new(256);

        let keys_a = ["k1", "k3", "k5"];
        let mut lock_a = Lock::new(keys_a.iter());
        let keys_b = ["k4", "k5", "k6"];
        let mut lock_b = Lock::new(keys_b.iter());
        let cid_a: u64 = 1;
        let cid_b: u64 = 2;

        // a acquire lock success
        let acquired_a = latches.acquire(&mut lock_a, cid_a);
        assert!(acquired_a);

        // b acquire lock failed
        let mut acquired_b = latches.acquire(&mut lock_b, cid_b);
        assert!(!acquired_b);

        // a release lock, and get wakeup list
        let wakeup = latches.release(&lock_a, cid_a, None);
        assert_eq!(wakeup[0], cid_b);

        // b acquire lock success
        acquired_b = latches.acquire(&mut lock_b, cid_b);
        assert!(acquired_b);
    }

    #[test]
    fn test_wakeup_by_multi_cmds() {
        let latches = Latches::new(256);

        let keys_a = ["k1", "k2", "k3"];
        let keys_b = ["k4", "k5", "k6"];
        let keys_c = ["k3", "k4"];
        let mut lock_a = Lock::new(keys_a.iter());
        let mut lock_b = Lock::new(keys_b.iter());
        let mut lock_c = Lock::new(keys_c.iter());
        let cid_a: u64 = 1;
        let cid_b: u64 = 2;
        let cid_c: u64 = 3;

        // a acquire lock success
        let acquired_a = latches.acquire(&mut lock_a, cid_a);
        assert!(acquired_a);

        // b acquire lock success
        let acquired_b = latches.acquire(&mut lock_b, cid_b);
        assert!(acquired_b);

        // c acquire lock failed, cause a occupied slot 3
        let mut acquired_c = latches.acquire(&mut lock_c, cid_c);
        assert!(!acquired_c);

        // a release lock, and get wakeup list
        let wakeup = latches.release(&lock_a, cid_a, None);
        assert_eq!(wakeup[0], cid_c);

        // c acquire lock failed again, cause b occupied slot 4
        acquired_c = latches.acquire(&mut lock_c, cid_c);
        assert!(!acquired_c);

        // b release lock, and get wakeup list
        let wakeup = latches.release(&lock_b, cid_b, None);
        assert_eq!(wakeup[0], cid_c);

        // finally c acquire lock success
        acquired_c = latches.acquire(&mut lock_c, cid_c);
        assert!(acquired_c);
    }

    #[test]
    fn test_wakeup_by_small_latch_slot() {
        let latches = Latches::new(5);

        let keys_a = ["k1", "k2", "k3"];
        let keys_b = ["k6", "k7", "k8"];
        let keys_c = ["k3", "k4"];
        let keys_d = ["k7", "k10"];
        let mut lock_a = Lock::new(keys_a.iter());
        let mut lock_b = Lock::new(keys_b.iter());
        let mut lock_c = Lock::new(keys_c.iter());
        let mut lock_d = Lock::new(keys_d.iter());
        let cid_a: u64 = 1;
        let cid_b: u64 = 2;
        let cid_c: u64 = 3;
        let cid_d: u64 = 4;

        let acquired_a = latches.acquire(&mut lock_a, cid_a);
        assert!(acquired_a);

        // c acquire lock failed, cause a occupied slot 3
        let mut acquired_c = latches.acquire(&mut lock_c, cid_c);
        assert!(!acquired_c);

        // b acquire lock success
        let acquired_b = latches.acquire(&mut lock_b, cid_b);
        assert!(acquired_b);

        // d acquire lock failed, cause a occupied slot 7
        let mut acquired_d = latches.acquire(&mut lock_d, cid_d);
        assert!(!acquired_d);

        // a release lock, and get wakeup list
        let wakeup = latches.release(&lock_a, cid_a, None);
        assert_eq!(wakeup[0], cid_c);

        // c acquire lock success
        acquired_c = latches.acquire(&mut lock_c, cid_c);
        assert!(acquired_c);

        // b release lock, and get wakeup list
        let wakeup = latches.release(&lock_b, cid_b, None);
        assert_eq!(wakeup[0], cid_d);

        // finally d acquire lock success
        acquired_d = latches.acquire(&mut lock_d, cid_d);
        assert!(acquired_d);
    }

    fn check_latch_holder(latches: &Latches, key: &[u8], expected_holder_cid: Option<u64>) {
        let hash = Lock::hash(&key);
        let actual_holder = latches.with_latch(hash, |l| l.get_first_req_by_hash(hash));
        assert_eq!(actual_holder, expected_holder_cid);
    }

    fn is_latches_empty(latches: &Latches) -> bool {
        for i in 0..(latches.size as u64) {
            if !latches.with_latch(i, |l| l.waiting.iter().all(|x| x.is_none())) {
                return false;
            }
        }
        true
    }

    fn test_partially_releasing_impl(size: usize) {
        let latches = Latches::new(size);

        // Single key.
        let key = b"k1";
        let mut lock = Lock::new(once(key));
        assert!(latches.acquire(&mut lock, 1));
        assert!(!is_latches_empty(&latches));
        let mut lock2 = Lock::new(once(key));
        let wakeup = latches.release(&lock, 1, Some((2, &lock2)));
        assert!(wakeup.is_empty());
        check_latch_holder(&latches, key, Some(2));
        lock2.force_assume_acquired();
        let wakeup = latches.release(&lock2, 2, None);
        assert!(wakeup.is_empty());
        assert!(is_latches_empty(&latches));

        // Single key with queueing commands.
        let mut lock = Lock::new(once(key));
        let mut queueing_lock = Lock::new(once(key));
        assert!(latches.acquire(&mut lock, 3));
        assert!(!latches.acquire(&mut queueing_lock, 4));
        let mut lock2 = Lock::new(once(key));
        let wakeup = latches.release(&lock, 3, Some((5, &lock2)));
        assert!(wakeup.is_empty());
        check_latch_holder(&latches, key, Some(5));
        lock2.force_assume_acquired();
        let wakeup = latches.release(&lock2, 5, None);
        assert_eq!(wakeup, vec![4u64]);
        assert!(latches.acquire(&mut queueing_lock, 4));
        let wakeup = latches.release(&queueing_lock, 4, None);
        assert!(wakeup.is_empty());
        assert!(is_latches_empty(&latches));

        // Multi keys, keep all.
        let keys = vec![b"k1", b"k2", b"k3", b"k4"];
        let mut lock = Lock::new(keys.iter());
        assert!(latches.acquire(&mut lock, 11));
        let mut lock2 = Lock::new(keys.iter());
        let wakeup = latches.release(&lock, 11, Some((12, &lock2)));
        assert!(wakeup.is_empty());
        for &key in &keys {
            check_latch_holder(&latches, key, Some(12));
        }
        assert!(!is_latches_empty(&latches));
        lock2.force_assume_acquired();
        let wakeup = latches.release(&lock2, 12, None);
        assert!(wakeup.is_empty());
        assert!(is_latches_empty(&latches));

        // Multi keys, keep all, with queueing command.
        let mut lock = Lock::new(keys.iter());
        assert!(latches.acquire(&mut lock, 11));
        let mut queueing_locks: Vec<_> = keys.iter().map(|k| Lock::new(once(k))).collect();
        for (cid, lock) in (12..16).zip(queueing_locks.iter_mut()) {
            assert!(!latches.acquire(lock, cid));
        }
        let mut lock2 = Lock::new(keys.iter());
        let wakeup = latches.release(&lock, 11, Some((17, &lock2)));
        assert!(wakeup.is_empty());
        for &key in &keys {
            check_latch_holder(&latches, key, Some(17));
        }
        assert!(!is_latches_empty(&latches));
        lock2.force_assume_acquired();
        let mut wakeup = latches.release(&lock2, 17, None);
        wakeup.sort_unstable();
        // Wake up queueing commands.
        assert_eq!(wakeup, vec![12u64, 13, 14, 15]);
        for (cid, mut lock) in (12..16).zip(queueing_locks) {
            assert!(latches.acquire(&mut lock, cid));
            let wakeup = latches.release(&lock, cid, None);
            assert!(wakeup.is_empty());
        }
        assert!(is_latches_empty(&latches));

        // 4 keys, keep 2 of them.
        for (i1, &k1) in keys[0..3].iter().enumerate() {
            for &k2 in keys[i1 + 1..4].iter() {
                let mut lock = Lock::new(keys.iter());
                assert!(latches.acquire(&mut lock, 21));
                let mut lock2 = Lock::new(vec![k1, k2]);
                let wakeup = latches.release(&lock, 21, Some((22, &lock2)));
                assert!(wakeup.is_empty());
                check_latch_holder(&latches, k1, Some(22));
                check_latch_holder(&latches, k2, Some(22));
                lock2.force_assume_acquired();
                let wakeup = latches.release(&lock2, 22, None);
                assert!(wakeup.is_empty());
                assert!(is_latches_empty(&latches));
            }
        }

        // 4 keys keep 2 of them, with queueing commands.
        for (i1, &k1) in keys[0..3].iter().enumerate() {
            for (i2, &k2) in keys[i1 + 1..4].iter().enumerate() {
                let mut lock = Lock::new(keys.iter());
                assert!(latches.acquire(&mut lock, 21));

                let mut queueing_locks: Vec<_> = keys.iter().map(|k| Lock::new(once(k))).collect();
                for (cid, lock) in (22..26).zip(queueing_locks.iter_mut()) {
                    assert!(!latches.acquire(lock, cid));
                }

                let mut lock2 = Lock::new(vec![k1, k2]);
                let mut wakeup = latches.release(&lock, 21, Some((27, &lock2)));
                assert_eq!(wakeup.len(), 2);

                // The latch of k1 and k2 is preempted, and queueing locks on the other two keys
                // will be woken up.
                let preempted_cids = vec![(i1 + 22) as u64, (i1 + 1 + i2 + 22) as u64];
                let expected_wakeup_cids: Vec<_> = (22..26u64)
                    .filter(|x| !preempted_cids.contains(x))
                    .collect();
                wakeup.sort_unstable();
                assert_eq!(wakeup, expected_wakeup_cids);

                check_latch_holder(&latches, k1, Some(27));
                check_latch_holder(&latches, k2, Some(27));

                lock2.force_assume_acquired();
                let mut wakeup = latches.release(&lock2, 27, None);
                wakeup.sort_unstable();
                assert_eq!(wakeup, preempted_cids);

                for (cid, mut lock) in (22..26).zip(queueing_locks) {
                    assert!(latches.acquire(&mut lock, cid));
                    let wakeup = latches.release(&lock, cid, None);
                    assert!(wakeup.is_empty());
                }

                assert!(is_latches_empty(&latches));
            }
        }
    }

    #[test]
    fn test_partially_releasing() {
        test_partially_releasing_impl(256);
        test_partially_releasing_impl(4);
        test_partially_releasing_impl(2);
    }
}
