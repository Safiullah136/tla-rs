# Short entries: Fast Paxos, Generalized Paxos, Mencius, Gryff, Janus, M2Paxos, Tiga, Domino

## Fast Paxos (Lamport, Distributed Computing 19(2), 2006)
- **Spec**: Lamport's TLA+ (MSR publication page; indexed in tlaplus/Examples `specifications/fastpaxos`, where TLC checked nontriviality and consistency). There is also a `SimplifiedFastPaxos` spec in tlaplus/Examples (FastPaxos.tla 6.3 KB with a .cfg).
- **Prior verification**: Fast Paxos safety was proved in Ivy/EPR in "Paxos Made EPR" (Padon et al., OOPSLA 2017), and a TLAPS attempt exists in `alexis51151/epaxos-fix/tla+/FastPaxos/`.
- **Implementations**: none by the author. Third-party: `imdea-software/swiftpaxos/fastpaxos` (Go, 404 lines, "uncoordinated collision recovery"), frankenpaxos `fastpaxos`/`fastmultipaxos` (Scala), and baselines in Nezha (VLDB'23) and Domino (CoNEXT'20).
- **Verdict: No.** There is no authors' implementation or benchmark to beat. As a warm-up single-decree fast-path proof it is fine, but it is not a case study.

## Generalized Paxos (Lamport, MSR-TR-2005-33, 2005)
- **Spec**: the TLA+ appendix of the tech report (abstract generalized consensus with c-structs, plus the algorithm).
- **Implementation**: `efficient/epaxos/src/gpaxos/gpaxos.go` (Go, 928 lines, by the EPaxos authors). SOSP'13 says it "runs at less than 1/4 the speed of EPaxos", has a 3-RTT slow path via the leader, and shows high 99th-percentile latency from checkpoint commits. efficient/epaxos issue #7 (2016, open): "GenPaxos not replying back to client". MDCC (EuroSys'13) used Generalized Paxos, but its code is not public as far as I know.
- **Verdict: No.** The implementation is not the spec authors' own, it is a known-slow straw man, and the c-struct abstraction is heavy.

## Mencius (Mao, Junqueira, Marzullo, OSDI'08)
- A rotating-leader Multi-Paxos: instances are pre-assigned round-robin, and a replica with nothing to propose skips its slots.
- **Spec**: no TLA+ by the authors that I found; the paper has proofs.
- **Implementation**: the authors' original code is not public (not found). There is a Go implementation in efficient/epaxos (`mencius.go`, 897 lines; efficient/epaxos issue #21 reports a message-processing error, and otrack fixed Mencius in 2019).
- Log-shaped and Paxos-family, so the spec and proof are easy.
- **Verdict: No** as the main case: there is no original implementation. It could serve as a cheap second protocol on the EPaxos benchmark harness, which already includes it.

## Gryff (Burke, Cheng, Lloyd, NSDI'20)
- Unifies EPaxos (for read-modify-writes) with ABD shared registers (for reads and writes) using carstamps.
- **Spec**: no own TLA+; `tla+/` holds only a copy of the EPaxos spec. Proofs are in the tech report.
- **Implementation**: `matthelb/gryff` (Go, `faea8bf` 2020-04-01, 8 stars; `src/gryff/` 3.9K lines; the whole repo is 20K Go lines including the EPaxos code base). CloudLab WAN experiments.
- EPaxos* notes that Gryff uses EPaxos as a black box and "inherits its bugs".
- **Verdict: No.** No own spec, a WAN tail-latency benchmark, and it inherits EPaxos issues.

## Janus (Mu, Nelson, Lloyd, Li, OSDI'16)
- Transactions with EPaxos-style ordering, using fast quorums of all processes.
- **Spec**: none found.
- **Implementation**: `NYU-NEWS/janus` (C++, 51 stars, pushed 2024-03-13). fantoch has "Janus*".
- **Verdict: No.** It is transactional and has no spec.

## M2Paxos (Peluso et al., DSN'16)
- Multi-leader, with ownership of objects.
- **Spec**: TLA+ by G. Losa (losa.fr/M2Paxos; indexed in tlaplus/Examples). An open-source Go implementation is cited by the Caesar paper.
- Not examined further: it is an older DSN-only line, superseded by Caesar, Atlas and Tempo.
- **Verdict: No** (not investigated in depth).

## Tiga (Geng et al., SOSP'25) and Domino (Yan et al., CoNEXT'20)
- Tiga uses synchronized clocks for geo-distributed **transactions** (repo New-Consensus-Concurrency-Control/Tiga, also forked at otrack/Tiga).
- Domino is a Fast-Paxos-plus-Mencius hybrid using clock predictions.
- I did not check either for formal specs.
- **Verdict: not assessed**: transactions (Tiga) and WAN-latency focus (Domino).
