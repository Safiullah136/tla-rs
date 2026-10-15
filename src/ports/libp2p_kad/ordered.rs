//! Ordered-vector replacement for the upstream distance-keyed BTreeMap.
use super::*;

verus! {

pub fn find_slot(keys: &Vec<Distance>, key: Distance) -> (i: usize)
    requires ordered(keys@),
    ensures i <= keys.len(), slot_at(keys@, key, i as int), i as int == slot(keys@, key),
        (i < keys.len() && keys@[i as int] == key) == keys@.contains(key),
{
    let mut lo = 0usize;
    let mut hi = keys.len();
    while lo < hi
        invariant lo <= hi <= keys.len(), ordered(keys@),
            forall|j: int| 0 <= j < lo ==> distance_lt(#[trigger] keys@[j], key),
            forall|j: int| hi <= j < keys.len() ==> !distance_lt(#[trigger] keys@[j], key),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if keys[mid].less(&key) {
            proof {
                assert forall|j: int| 0 <= j <= mid implies distance_lt(#[trigger] keys@[j], key) by {
                    if j < mid { lemma_distance_order(keys@[j], keys@[mid as int], key); }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|j: int| mid <= j < keys.len() implies !distance_lt(#[trigger] keys@[j], key) by {
                    if mid < j { lemma_distance_order(keys@[mid as int], keys@[j], key); }
                }
            }
            hi = mid;
        }
    }
    let i = lo;
    proof {
        lemma_slot_unique(keys@, key, i as int);
        assert forall|j: int| 0 <= j < keys.len() && keys@[j] == key implies j == i by {
            lemma_distance_order(key, key, key);
            if i < j { lemma_distance_order(keys@[i as int], key, key); }
        }
        if keys@.contains(key) {
            let j = choose|j: int| 0 <= j < keys.len() && keys@[j] == key;
            assert(j == i);
        }
    }
    i
}

/// Each Vec::insert is a real executable write. The two writes are an open
/// segment until the enclosing accepted callback closes its atomic Success.
pub fn insert_candidate(keys: &mut Vec<Distance>, peers: &mut Vec<PeerState>, key: Distance)
    -> (r: (bool, Ghost<Seq<Write>>))
    requires ordered(old(keys)@), old(keys).len() == old(peers).len(),
    ensures
        keys@ == insert_keys(old(keys)@, key),
        peers@ == insert_peers(old(keys)@, old(peers)@, key),
        ordered(keys@), keys.len() == peers.len(),
        count_waiting(peers@) == count_waiting(old(peers)@),
        r.0 == !old(keys)@.contains(key),
        r.1@ == if r.0 {
            seq![Write::InsertKey { index: slot(old(keys)@, key), key },
                Write::InsertPeer { index: slot(old(keys)@, key), value: PeerState::NotContacted }]
        } else { Seq::empty() },
{
    let i = find_slot(keys, key);
    if i < keys.len() && !key.less(&keys[i]) {
        proof { lemma_distance_order(key, keys@[i as int], key); }
        return (false, Ghost(Seq::empty()));
    }
    let ghost before_keys = keys@;
    let ghost before_peers = peers@;
    keys.insert(i, key);
    let ghost writes = seq![Write::InsertKey { index: i as int, key }];
    peers.insert(i, PeerState::NotContacted);
    let ghost writes = writes.push(Write::InsertPeer { index: i as int, value: PeerState::NotContacted });
    proof {
        assert(keys@ =~= insert_at(before_keys, i as int, key));
        assert(peers@ =~= insert_at(before_peers, i as int, PeerState::NotContacted));
        lemma_insert(before_keys, before_peers, key);
        assert(writes =~= seq![Write::InsertKey { index: i as int, key },
            Write::InsertPeer { index: i as int, value: PeerState::NotContacted }]);
    }
    (true, Ghost(writes))
}

pub proof fn lemma_append_writes(s: State, first: Seq<Write>, second: Seq<Write>)
    ensures apply_writes(s, first + second) == apply_writes(apply_writes(s, first), second),
    decreases second.len(),
{
    if second.len() == 0 { assert(first + second =~= first); }
    else {
        assert((first + second).drop_last() =~= first + second.drop_last());
        lemma_append_writes(s, first, second.drop_last());
    }
}
pub proof fn lemma_insertion_writes(s: State, key: Distance, writes: Seq<Write>)
    requires ordered(s.keys), s.keys.len() == s.peers.len(),
        writes == if !s.keys.contains(key) {
            seq![Write::InsertKey { index: slot(s.keys, key), key },
                Write::InsertPeer { index: slot(s.keys, key), value: PeerState::NotContacted }]
        } else { Seq::empty() },
    ensures apply_writes(s, writes) == (State {
        keys: insert_keys(s.keys, key), peers: insert_peers(s.keys, s.peers, key), ..s
    }),
{
    if !s.keys.contains(key) {
        let a = Write::InsertKey { index: slot(s.keys, key), key };
        let b = Write::InsertPeer { index: slot(s.keys, key), value: PeerState::NotContacted };
        lemma_single_write(s, a);
        lemma_push_write(s, seq![a], b);
        assert(writes =~= seq![a].push(b));
    }
}

pub proof fn lemma_seed(input: Seq<Distance>)
    ensures ordered(seed_prefix(input)), seed_prefix(input).len() <= input.len(),
        forall|key: Distance| #![auto] seed_prefix(input).contains(key) == input.contains(key),
    decreases input.len(),
{
    if input.len() > 0 {
        lemma_seed(input.drop_last());
        let keys = seed_prefix(input.drop_last());
        lemma_insert(keys, Seq::new(keys.len(), |i: int| PeerState::NotContacted), input.last());
        assert forall|key: Distance| #![auto] seed_prefix(input).contains(key) == input.contains(key) by {
            lemma_contains_drop_last(input, key);
        }
    }
}

pub proof fn lemma_progress_extend(s: State, base: State, prefix: Seq<Distance>, key: Distance)
    requires wf(s), wf(base), base.keys == s.keys, s.keys.len() > 0,
    ensures made_progress(s, prefix.push(key)) ==
        ((!discovered(base, prefix).keys.contains(key) && distance_lt(key, response_range(s))) || made_progress(s, prefix)),
{
    lemma_discovered(base, prefix);
    if made_progress(s, prefix) && s.keys.len() >= s.k {
        let i = choose|i: int| #![auto] 0 <= i < prefix.len() && !s.keys.contains(prefix[i]) && distance_lt(prefix[i], response_range(s));
        assert(prefix.push(key)[i] == prefix[i]);
    }
    if made_progress(s, prefix.push(key)) && s.keys.len() >= s.k {
        let i = choose|i: int| #![auto] 0 <= i < prefix.push(key).len()
            && !s.keys.contains(prefix.push(key)[i]) && distance_lt(prefix.push(key)[i], response_range(s));
        if i < prefix.len() { assert(made_progress(s, prefix)); }
        else if prefix.contains(key) {
            let j = choose|j: int| 0 <= j < prefix.len() && prefix[j] == key;
            assert(made_progress(s, prefix));
        }
    }
    if !discovered(base, prefix).keys.contains(key) && distance_lt(key, response_range(s)) {
        assert(prefix.push(key)[prefix.len() as int] == key);
        assert(made_progress(s, prefix.push(key)));
    }
}

pub proof fn lemma_result_extend(keys: Seq<Distance>, peers: Seq<PeerState>, end: int, k: nat)
    requires keys.len() == peers.len(), 0 <= end < keys.len(),
    ensures result_keys(keys.take(end + 1), peers.take(end + 1), k) ==
        if peers[end] == PeerState::Succeeded && result_keys(keys.take(end), peers.take(end), k).len() < k {
            result_keys(keys.take(end), peers.take(end), k).push(keys[end])
        } else { result_keys(keys.take(end), peers.take(end), k) },
{
    assert(keys.take(end + 1).drop_last() =~= keys.take(end));
    assert(peers.take(end + 1).drop_last() =~= peers.take(end));
    let all = successful(keys.take(end), peers.take(end));
    if peers[end] == PeerState::Succeeded {
        if all.len() < k { assert(all.push(keys[end]).take(all.len() as int + 1) =~= all.push(keys[end])); }
        else { assert(all.push(keys[end]).take(k as int) =~= all.take(k as int)); }
    }
}
pub proof fn lemma_results_saturated(keys: Seq<Distance>, peers: Seq<PeerState>, end: int, k: nat)
    requires keys.len() == peers.len(), 0 <= end <= keys.len(),
        result_keys(keys.take(end), peers.take(end), k).len() == k,
    ensures result_keys(keys, peers, k) == result_keys(keys.take(end), peers.take(end), k),
    decreases keys.len(),
{
    if end == keys.len() {
        assert(keys.take(end) =~= keys);
        assert(peers.take(end) =~= peers);
    } else {
        assert(keys.drop_last().take(end) =~= keys.take(end));
        assert(peers.drop_last().take(end) =~= peers.take(end));
        lemma_results_saturated(keys.drop_last(), peers.drop_last(), end, k);
        lemma_result_extend(keys, peers, keys.len() as int - 1, k);
        assert(keys.take(keys.len() as int - 1) =~= keys.drop_last());
        assert(peers.take(peers.len() as int - 1) =~= peers.drop_last());
        assert(keys.take(keys.len() as int) =~= keys);
        assert(peers.take(peers.len() as int) =~= peers);
    }
}

pub proof fn lemma_successful_order(keys: Seq<Distance>, peers: Seq<PeerState>)
    requires ordered(keys), keys.len() == peers.len(),
    ensures ordered(successful(keys, peers)), successful(keys, peers).len() == count_success(peers),
        forall|key: Distance| successful(keys, peers).contains(key) ==
            (exists|i: int| 0 <= i < keys.len() && keys[i] == key && peers[i] == PeerState::Succeeded),
    decreases keys.len(),
{
    if keys.len() > 0 {
        lemma_successful_order(keys.drop_last(), peers.drop_last());
        let prev = successful(keys.drop_last(), peers.drop_last());
        if peers.last() == PeerState::Succeeded {
            assert forall|i: int, j: int| 0 <= i < j < prev.push(keys.last()).len()
                implies distance_lt(#[trigger] prev.push(keys.last())[i], #[trigger] prev.push(keys.last())[j]) by {
                if j == prev.len() {
                    assert(prev.contains(prev[i]));
                    let t = choose|t: int| 0 <= t < keys.drop_last().len()
                        && keys.drop_last()[t] == prev[i] && peers.drop_last()[t] == PeerState::Succeeded;
                    assert(distance_lt(keys[t], keys.last()));
                }
            }
        }
        assert forall|key: Distance| successful(keys, peers).contains(key) ==
            (exists|i: int| 0 <= i < keys.len() && keys[i] == key && peers[i] == PeerState::Succeeded) by {
            let all = successful(keys, peers);
            if peers.last() == PeerState::Succeeded {
                assert(all == prev.push(keys.last()));
                assert(all.drop_last() =~= prev);
                lemma_contains_drop_last(all, key);
                assert(all.contains(key) == (prev.contains(key) || keys.last() == key));
            } else { assert(all == prev); }
            if successful(keys, peers).contains(key) {
                if prev.contains(key) {
                    let i = choose|i: int| 0 <= i < keys.drop_last().len()
                        && keys.drop_last()[i] == key && peers.drop_last()[i] == PeerState::Succeeded;
                    assert(0 <= i < keys.len() && keys[i] == key && peers[i] == PeerState::Succeeded);
                } else {
                    let last = keys.len() as int - 1;
                    assert(0 <= last < keys.len() && keys[last] == key && peers[last] == PeerState::Succeeded);
                }
            }
            if exists|i: int| 0 <= i < keys.len() && keys[i] == key && peers[i] == PeerState::Succeeded {
                let i = choose|i: int| 0 <= i < keys.len() && keys[i] == key && peers[i] == PeerState::Succeeded;
                if i < keys.len() - 1 {
                    assert(keys.drop_last()[i] == key && peers.drop_last()[i] == PeerState::Succeeded);
                    assert(prev.contains(key));
                } else {
                    assert(keys.last() == key && peers.last() == PeerState::Succeeded);
                    assert(all.contains(key));
                }
            }
        }
    }
}

} // verus!
