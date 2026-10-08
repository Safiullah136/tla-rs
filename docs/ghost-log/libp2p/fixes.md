# libp2p-kad: the fixes, proved (branch `libp2p-kad-fixes`)

> Started 2026-10-08 at the user's request, after O-K1 showed that KAD-10 stalls disjoint lookups in
> practice (`roadmap.md` §0.1). The branch starts from the closed line (`libp2p-kad-spec` at 8feb32cf). On this
> branch the port is no longer upstream's code: each fix changes the code on purpose.

## 1. What a fix is here

Every code violation of the K line is a gate row: an axiom, or a `requires` the code cannot meet. The proof
holds because of that row. A fix here is complete only when all of the following hold:

1. **The code.** The smallest change that makes the code do what the spec says, in upstream's style. Each changed
   line is marked `// [fix, KAD-xx]`. Ghost code may change with it.
2. **The proof.** The gate row's axiom or `requires` is deleted, and the kad modules verify without it. Any
   contract the fix strengthens is stated and proved, not assumed.
3. **The spec.** It does not change. A fix that seems to need a spec change is stopped and brought to the user.
4. **The checks.** On a fork carrying the fixed port:
   - upstream's kad suite passes;
   - the finding's witness no longer shows the bad outcome;
   - the lifecycle differential still agrees wherever the fix does not change behaviour;
   - O-K1's workload is rerun for KAD-10, and the perf suite at the end.
5. **The record.** A row in §3: the change, the proof delta, the evidence file, the commit.

Out of scope:
- KAD-09: it lies outside the spec.
- KAD-04 case C: never ruled a violation (`findings.md` §4).

## 2. The order

Smallest and most local first. Fixes that change request identity or the handler come last, because they touch
the trusted transport boundary (KG2, KG20) and may need its contract restated.

| Tier | Finding (gate) | The bug | The fix, as planned |
|---|---|---|---|
| 1 | KAD-10 (KG38) | the disjoint iterator records an outcome only if the owning path takes it | record the outcome whenever it is still `Waiting` (O-K1's `kg38fix.diff`) |
| 1 | KAD-06 (KG13) | with `record_ttl = None`, a received finite deadline becomes "never expires" | keep the received deadline when no local TTL caps it |
| 1 | KAD-14 (KG16) | closer-peer replies are cut at `K_VALUE`, not the replication factor | cut at the replication factor, as `find_closest_local_peers` documents |
| 1 | KAD-08 (KG15) | the closest-buckets walk visits bucket 0 twice | visit each bucket once (the first cut's `kbucket.rs` hunk) |
| 1 | KAD-03 (KG21) | `put_record_to`'s quorum counts duplicate destinations | deduplicate the destinations before the quorum check |
| 1 | KAD-05 (KG25) | `record_to_proto` floors the remaining lifetime, and 0 means "never expires" | round up, so a live record is sent with a positive TTL |
| 1 | KAD-16 (KG29) | a GET_PROVIDERS reply's providers become lookup candidates | learn only the reply's closer peers |
| 2 | KAD-18 (KG30) | a late reply of a peer the query counts as failed still reports a record or providers | report only what the query took (`on_success` returned true) |
| 2 | KAD-15 (KG26) | after `stop_providing`, a running publication keeps announcing the node | `stop_providing` finishes the key's running publications |
| 2 | KAD-04 A/B/D (KG31–KG33) | the jobs act on snapshot copies without checking the store | check the current record or provider before removing or publishing |
| 2 | KAD-07 (KG12) | `start_providing` reports success although the store dropped the own record | report the store's refusal, or keep the own record when a list is full |
| 2 | KAD-11/12/13 (KG10) | `Config`'s setters accept durations the behaviour cannot use | the setters bound what they accept, so `with_config` needs no `wf` from the caller |
| 3 | KAD-02 (KG37) | a reply to an ended bootstrap phase is taken by the next phase | tag requests with the query's phase; drop replies of another phase |
| 3 | KAD-01 (KG28) | a response is not checked against the request it answers | check the reply's kind, key and value against the pending request |
| 3 | KAD-17 (KG27) | `ProtocolConfirmed` is reported on inbound streams too | confirm only on a stream the node opened |

## 3. Record

| Finding | Commit | Code change | Proof delta | Evidence |
|---|---|---|---|---|
| KAD-10 (KG38) | 41ee2d8a | `disjoint.rs` `on_failure` / `on_success`: `if updated { record }` -> record if the cache still says `Waiting` (2 sites); a regression test | `axiom_owner_waits` deleted; the iterator's invariant `outcomes_ok` proves what the axiom assumed; a ghost set `glearned` keeps the union view equal to the spec's after a reply nobody takes; `takes` in the `Query` contracts | [fix-kad10.txt](evidence/fix-kad10.txt) |
| KAD-06 (KG13) | (this commit) | `behaviour.rs` `record_received`: the stored deadline is the earlier of the received one and the local TTL's, `None` meaning "no deadline" (1 site); a regression test | the gate `record_ttl is Some` deleted (from `inv`, four `requires`, `with_config`'s `Config::kg13`); `lemma_publish_guard` admits a record stored with no deadline; no new lemma | [fix-kad06.txt](evidence/fix-kad06.txt) |

## 4. How each fix was made

### KAD-10 (KG38): an outcome the owning path does not take

**The bug.** The disjoint iterator records a request's outcome (`ResponseState`) only when the path that sent the
request takes it. That path takes nothing once it has finished. A later reply is then recorded nowhere: the peer
stays `Waiting`, and any path that reaches the peer afterwards waits for a request that is no longer out. It waits
until the idle connection closes or the per-peer timeout expires, 10 s in both cases (O-K1, `roadmap.md` §0.1).
The first cut's correction recorded the outcome when some other path took it. That misses the case where no path
was waiting yet, which is the case O-K1 measured.

**The code** (`query/peers/closest/disjoint.rs`, both callbacks):

```rust
// before: if updated { response = Failed }            (Succeeded in on_success)
// after:
match self.contacted_peers.get_mut(peer) {
    Some(ps) => { if let ResponseState::Waiting = ps.response { ps.response = ResponseState::Failed; } }
    None => {}
}
```

The return value (did the owning path take it) and the callbacks to the other paths are unchanged. The fix is the
same two lines in upstream's own code (`perf/stall/kg38fix.diff`, which O-K1 measured).

**The proof.** The gate was `axiom_owner_waits`: when a reply arrives for a peer still `Waiting`, its owning path
waits for it. With the fix that is no longer needed, and the proof changes in four places:
1. *The iterator's invariant.* `outcomes_ok` became two parts:
   - `recorded_ok`: no unfinished path waits for a peer whose outcome is recorded.
   - `waiting_ok` (new): a peer still `Waiting` is known to its owning path, and that path has either finished or
     still waits for it.

   `waiting_ok` is what the axiom assumed. It is now proved: by `next` (a new contact is `Waiting` in the path that
   made it, and a path waiting for a peer keeps waiting or times out), by the callbacks (a peer other than the one
   answered keeps its owner's state), and by `finish`. The view lemmas (`lemma_next_view`, `lemma_outcome_common`,
   `lemma_failure_view`, `lemma_success_view`, `lemma_finish_view`) prove it with no admit.
2. *The union view.* When the owning path has finished, it does not learn the reply's closer peers, but the spec's
   `learn` adds them to the query's candidates. A ghost field `glearned` (the peers of every recorded reply) closes
   the gap: the union view is the paths' candidates, the contacted peers and `glearned`. It is set in
   `on_success_collected` only.
3. *The query's contracts.* A disjoint lookup now records a late outcome even after every path has finished. So the
   `Query` contracts say "the query takes the outcome" with a predicate, `takes`: it waits for the peer and, unless
   it runs disjoint paths, has not finished. `on_failure`'s "a finished query stays" becomes "unless it runs
   disjoint paths". The per-path effect (`success_paths`) gives a finished owner nothing to learn. That matches the
   spec, whose `path_learn` leaves a finished path as it is. The spec is unchanged.
4. *The behaviour.* `learnt`, `responded`, `put_responded` and `informed` use `takes`, and `paths_learnt` leaves a
   finished owner's path as it was. No other proof changed.

Result: 746 items, 0 errors, no automatically chosen triggers. The KG38 row is gone.

**The checks.**
- A regression test (`outcome_recorded_when_owner_finished`, in the port's test module) stages the case: path 0
  learns D from A and contacts it, path 0 is finished (`finish_paths`), D's reply arrives, then path 1 reaches D.
  On unmodified upstream the test fails: D's outcome stays `Waiting`. On the fixed port it passes, and the lookup
  finishes at once.
- Upstream's suite passes with the test (74 + 4).
- O-K1's workload: no 10 s stall in 20 runs (upstream: 10 stalls in 7 of 10 runs).
- The finding's witness, the disjoint lifecycle traces (`fork/lifecycle_diff_fixes.py`): 134 traces are equal to the
  original's. 609 differ, and in each the first difference is the fix itself: a callback for a peer whose owning
  path has finished records the outcome (`S` or `F`) where the original leaves `W`. Everything else in those
  traces agrees up to that point, and the callbacks return what upstream returns. The other five trace families are
  equal (3,045 traces).
- The first cut's witnesses (the default run, `--records`, `--routing`; `fork/witnesses_first_cut.sh`) print the same
  lines as on upstream.

### KAD-06 (KG13): a received deadline dropped when no local TTL is set

**The bug.** When a node stores a record it received, the deadline should be the earlier of two: the deadline the
record carries and the node's own TTL (`record_ttl`). Upstream computes it as
`record.expires.or(expiration).min(expiration)`. `Option`'s order puts `None` before every `Some`, so `min` treats
`None` as the earliest deadline, not as "no deadline". With `record_ttl = None` (documented: "records never
expire"), `expiration` is `None` and every received record is stored as "never expires", even one that carries a
deadline. The comment right above the line says the opposite: "Only if neither TTL is set is the record stored
forever."

**The code** (`behaviour.rs`, `record_received`):

```rust
// before: record.expires = record.expires.or(expiration).min(expiration);
// after:
record.expires = match (record.expires, expiration) {
    (Some(a), Some(b)) => Some(if a <= b { a } else { b }),
    (a, None) => a,
    (None, b) => b,
};
```

When both deadlines are set, or only the local one, the result is upstream's. It differs only when the node has no
local TTL and the record carries a deadline: the deadline is kept.

**The proof.** The gate excluded `record_ttl = None` everywhere: the behaviour's invariant required
`record_ttl is Some`, four `requires` repeated it, and `with_config` required `Config::kg13()`. All of it is deleted.
Without the gate, the spec's `RecvPut` clause (the stored deadline is no later than the received one) holds for
`record_received` as written, with no new lemma. One lemma needed a wider precondition: `lemma_publish_guard`, which
checks the node's own `put_record`. With no local TTL, `put_record` stores a record without a deadline, a case the
gate had excluded; the lemma now admits it, and what it proves (the record is a query's source; it is live when a
TTL is set) is unchanged. No other proof changed.

Result: 746 items, 0 errors, no automatically chosen triggers. The KG13 row is gone, and `with_config` accepts
`record_ttl = None`.

**The checks.**
- A regression test (`received_record_keeps_its_deadline_without_local_ttl`, in the port's behaviour tests): node 0
  puts a record that expires in an hour to node 1, which has `record_ttl = None`. Node 1 must store it with a
  deadline. On unmodified upstream the test fails: node 1 stores `expires: None`. On the fixed port it passes.
- Upstream's suite passes with both regression tests (75 + 4).
- The finding's witness (`RECORD_INBOUND`, `--records`) now prints `finite=true` where upstream prints
  `finite=false`. Every other line of the first cut's witnesses is the same as upstream's.
- The lifecycle differential is the same as after KAD-10: no trace receives a record on a node without a local TTL.
