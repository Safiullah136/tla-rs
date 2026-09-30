---- MODULE WPaxosTrace ----
\* Directed scenario over the unmodified wpaxos.tla (ailidani/paxi tla/, commit 6823d0b).
\* Each script entry is one PlusCal step pair: start(self) choosing the label, then the label action.
EXTENDS wpaxos
VARIABLE k
L1 == <<1,1>>
L2 == <<2,1>>
A12 == <<1,2>>
A23 == <<2,3>>
A22 == <<2,2>>
Script == << <<L1,"p1a">>, <<L2,"p1a">>,
             <<L1,"p1b">>, <<A12,"p1b">>, <<A22,"p1b">>, <<A23,"p1b">>,
             <<L1,"p2a">>,
             <<L1,"p2b">>, <<A12,"p2b">>,
             <<L1,"p3">>,
             <<L1,"p1b">>, <<A12,"p1b">>, <<A22,"p1b">>, <<A23,"p1b">>,
             <<L2,"p2a">>,
             <<A22,"p2b">>, <<A23,"p2b">>,
             <<L2,"p3">> >>
Act(n, l) == CASE l = "p1a" -> p1a(n)
             []   l = "p1b" -> p1b(n)
             []   l = "p2a" -> p2a(n)
             []   l = "p2b" -> p2b(n)
             []   l = "p3"  -> p3(n)
TInit == Init /\ k = 0
TNext == /\ k < 2 * Len(Script)
         /\ LET e == Script[(k \div 2) + 1] IN
              IF k % 2 = 0 THEN start(e[1]) /\ pc'[e[1]] = e[2]
                           ELSE Act(e[1], e[2])
         /\ k' = k + 1
TSpec == TInit /\ [][TNext]_<<vars, k>>
====
