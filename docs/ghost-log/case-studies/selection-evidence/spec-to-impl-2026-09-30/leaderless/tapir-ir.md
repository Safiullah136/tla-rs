# TAPIR / Inconsistent Replication (SOSP'15, TOCS'18)

## 1. Paper
"Building Consistent Transactions with Inconsistent Replication", SOSP 2015. I. Zhang, N. K. Sharma, A. Szekeres, A. Krishnamurthy, D. R. K. Ports. Extended in TOCS 2018; tech report UW-CSE-14-12.
- IR (Inconsistent Replication) is a leaderless, unordered replication layer with inconsistent and consensus operations and a fast path via super-quorums (⌈3f/2⌉+1).
- TAPIR is a timestamp-OCC transaction protocol on top of IR. It commits in 1 RTT without a leader.
- It is transactional, not an SMR log.

## 2. Spec
**By the authors, in the repo**: `UWSysLab/tapir/proof/`, added in commit `a656b2a` (2017-06-08, "adding tla+ proof").

| File | Lines |
|---|---|
| IR.tla | 526 |
| IR_consensus.tla | 833 |
| TAPIR.tla | 272 |
| VR.tla | 763 |
| Test.tla | 64 |
| VR_MC_constants | TLC constants: 3 replicas, 1 client, max_vc 3 |

- `IR.tla` claims "(And a mechanically-checked proof of its correctness using TLAPS)". But the proof is `THEOREM Spec => []Inv` with the inductive step `<1>2. Inv /\ [Next]_vars => Inv' PROOF OBVIOUS`. That is **not a real TLAPS proof**: the invariant `FaultTolerance` is almost certainly not inductive as stated, and I found no proof obligations or fingerprints in the repo.
- `TAPIR.tla`'s `Inv == IR(1)!TypeOK /\ IR(1)!FaultTolerance` states **only IR's fault-tolerance property. It does not state TAPIR's serializability or linearizability.**
- In short: the model is written, TLC-checkable at tiny bounds, and the transactional correctness property is missing.

## 3. Implementation
- **UWSysLab/tapir**: C++ with a Java YCSB-T client. HEAD `c50d906` (2026-03-11, merge of zeldovich's PR "fix build on modern Linux", 2024-12-07). 428 stars.
- IR plus tapirstore is about 2.6K code lines (cloc). The repo also contains VR, a lock server and a strong store (OCC/2PL over VR).
- Dependencies are protobuf, libevent and openssl, all installed on this machine. I did not attempt a build.
- Durability: IR records are in memory. `lib/persistent_register.cc` fsyncs only the view number.
- Published: TAPIR reduces commit latency by 50% and increases throughput by 3x relative to conventional systems (Retwis, YCSB-T; SOSP'15/TOCS'18).

## 4. Prior verification — decisive
- MIT (Yun-Sheng Chang, Joseph Tassarotti, Frans Kaashoek, Nickolai Zeldovich) built and **formally verified a distributed transaction system with "partially-consistent replication (PCR)"** that "matches or exceeds that of TAPIR, a highly optimized, unverified research system with a similar design". Source: Iris Workshop 2025 talk, "Verifying a high-performance distributed transaction system using partially consistent replication"; Perennial/Grove, Go.
- Zeldovich's 2024 build fix in the TAPIR repo is consistent with that comparison.
- **The "verified beats TAPIR" case study has essentially been done.**

## 5. Verdict: **No**
TAPIR is transactional rather than an SMR log. The authors' spec lacks the key correctness property and its "TLAPS proof" is a stub. Most important, a verified system that matches or beats TAPIR already exists (MIT, 2025). Mention it as related work.
