---- MODULE MCProposerAcceptorReconfig_TTrace_1791167867 ----
EXTENDS Sequences, TLCExt, MCProposerAcceptorReconfig, Toolbox, MCProposerAcceptorReconfig_TEConstants, Naturals, TLC

_expression ==
    LET MCProposerAcceptorReconfig_TEExpression == INSTANCE MCProposerAcceptorReconfig_TEExpression
    IN MCProposerAcceptorReconfig_TEExpression!expression
----

_trace ==
    LET MCProposerAcceptorReconfig_TETrace == INSTANCE MCProposerAcceptorReconfig_TETrace
    IN MCProposerAcceptorReconfig_TETrace!trace
----

_inv ==
    ~(
        TLCGet("level") = Len(_TETrace)
        /\
        conf_store = ([generation |-> 3, members |-> {a2}, newMembers |-> NULL])
        /\
        acc_state = ((a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]))
        /\
        committed = ({})
        /\
        prop_conf = ((p1 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]))
        /\
        acc_conf = ((a1 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}] @@ a2 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL]))
        /\
        prop_state = ((p1 :> [term |-> 1, wal |-> <<>>, state |-> "leader", votes |-> (a2 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<[term |-> 0, lsn |-> 1], [term |-> 1, lsn |-> 1]>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]))
        /\
        elected_history = (<<2>>)
    )
----

_init ==
    /\ elected_history = _TETrace[1].elected_history
    /\ conf_store = _TETrace[1].conf_store
    /\ acc_conf = _TETrace[1].acc_conf
    /\ acc_state = _TETrace[1].acc_state
    /\ committed = _TETrace[1].committed
    /\ prop_state = _TETrace[1].prop_state
    /\ prop_conf = _TETrace[1].prop_conf
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
        /\ elected_history  = _TETrace[i].elected_history
        /\ elected_history' = _TETrace[j].elected_history
        /\ conf_store  = _TETrace[i].conf_store
        /\ conf_store' = _TETrace[j].conf_store
        /\ acc_conf  = _TETrace[i].acc_conf
        /\ acc_conf' = _TETrace[j].acc_conf
        /\ acc_state  = _TETrace[i].acc_state
        /\ acc_state' = _TETrace[j].acc_state
        /\ committed  = _TETrace[i].committed
        /\ committed' = _TETrace[j].committed
        /\ prop_state  = _TETrace[i].prop_state
        /\ prop_state' = _TETrace[j].prop_state
        /\ prop_conf  = _TETrace[i].prop_conf
        /\ prop_conf' = _TETrace[j].prop_conf

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("MCProposerAcceptorReconfig_TTrace_1791167867.json", _TETrace)

=============================================================================

 Note that you can extract this module `MCProposerAcceptorReconfig_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `MCProposerAcceptorReconfig_TEExpression.tla` file takes precedence 
  over the module `MCProposerAcceptorReconfig_TEExpression` below).

---- MODULE MCProposerAcceptorReconfig_TEExpression ----
EXTENDS Sequences, TLCExt, MCProposerAcceptorReconfig, Toolbox, MCProposerAcceptorReconfig_TEConstants, Naturals, TLC

expression == 
    [
        \* To hide variables of the `MCProposerAcceptorReconfig` spec from the error trace,
        \* remove the variables below.  The trace will be written in the order
        \* of the fields of this record.
        elected_history |-> elected_history
        ,conf_store |-> conf_store
        ,acc_conf |-> acc_conf
        ,acc_state |-> acc_state
        ,committed |-> committed
        ,prop_state |-> prop_state
        ,prop_conf |-> prop_conf
        
        \* Put additional constant-, state-, and action-level expressions here:
        \* ,_stateNumber |-> _TEPosition
        \* ,_elected_historyUnchanged |-> elected_history = elected_history'
        
        \* Format the `elected_history` variable as Json value.
        \* ,_elected_historyJson |->
        \*     LET J == INSTANCE Json
        \*     IN J!ToJson(elected_history)
        
        \* Lastly, you may build expressions over arbitrary sets of states by
        \* leveraging the _TETrace operator.  For example, this is how to
        \* count the number of times a spec variable changed up to the current
        \* state in the trace.
        \* ,_elected_historyModCount |->
        \*     LET F[s \in DOMAIN _TETrace] ==
        \*         IF s = 1 THEN 0
        \*         ELSE IF _TETrace[s].elected_history # _TETrace[s-1].elected_history
        \*             THEN 1 + F[s-1] ELSE F[s-1]
        \*     IN F[_TEPosition - 1]
    ]

=============================================================================



Parsing and semantic processing can take forever if the trace below is long.
 In this case, it is advised to uncomment the module below to deserialize the
 trace from a generated binary file.

\*
\*---- MODULE MCProposerAcceptorReconfig_TETrace ----
\*EXTENDS IOUtils, MCProposerAcceptorReconfig, MCProposerAcceptorReconfig_TEConstants, TLC
\*
\*trace == IODeserialize("MCProposerAcceptorReconfig_TTrace_1791167867.bin", TRUE)
\*
\*=============================================================================
\*

---- MODULE MCProposerAcceptorReconfig_TETrace ----
EXTENDS MCProposerAcceptorReconfig, MCProposerAcceptorReconfig_TEConstants, TLC

trace == 
    <<
    ([conf_store |-> [generation |-> 1, members |-> {a1}, newMembers |-> NULL],acc_state |-> (a1 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ a2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<>>]),
    ([conf_store |-> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}],acc_state |-> (a1 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ a2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<>>]),
    ([conf_store |-> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ a2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> (a1 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<>>]),
    ([conf_store |-> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ a2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "leader", votes |-> (a1 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<[term |-> 0, lsn |-> 1], [term |-> 1, lsn |-> 1]>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<1>>]),
    ([conf_store |-> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}] @@ a2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "leader", votes |-> (a1 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<[term |-> 0, lsn |-> 1], [term |-> 1, lsn |-> 1]>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<1>>]),
    ([conf_store |-> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}] @@ a2 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "leader", votes |-> (a1 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<[term |-> 0, lsn |-> 1], [term |-> 1, lsn |-> 1]>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<1>>]),
    ([conf_store |-> [generation |-> 3, members |-> {a2}, newMembers |-> NULL],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}] @@ a2 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "leader", votes |-> (a1 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<[term |-> 0, lsn |-> 1], [term |-> 1, lsn |-> 1]>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<1>>]),
    ([conf_store |-> [generation |-> 3, members |-> {a2}, newMembers |-> NULL],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}] @@ a2 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "leader", votes |-> (a1 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<[term |-> 0, lsn |-> 1], [term |-> 1, lsn |-> 1]>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<1>>]),
    ([conf_store |-> [generation |-> 3, members |-> {a2}, newMembers |-> NULL],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 0, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}] @@ a2 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<1>>]),
    ([conf_store |-> [generation |-> 3, members |-> {a2}, newMembers |-> NULL],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}] @@ a2 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> (a2 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<1>>]),
    ([conf_store |-> [generation |-> 3, members |-> {a2}, newMembers |-> NULL],acc_state |-> (a1 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>] @@ a2 :> [term |-> 1, wal |-> <<>>, termHistory |-> <<[term |-> 0, lsn |-> 1]>>]),committed |-> {},prop_conf |-> (p1 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL] @@ p2 :> [generation |-> 1, members |-> {a1}, newMembers |-> NULL]),acc_conf |-> (a1 :> [generation |-> 2, members |-> {a1}, newMembers |-> {a2}] @@ a2 :> [generation |-> 3, members |-> {a2}, newMembers |-> NULL]),prop_state |-> (p1 :> [term |-> 1, wal |-> <<>>, state |-> "leader", votes |-> (a2 :> [termHistory |-> <<[term |-> 0, lsn |-> 1]>>, flushLsn |-> 1]), nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<[term |-> 0, lsn |-> 1], [term |-> 1, lsn |-> 1]>>] @@ p2 :> [term |-> 1, wal |-> <<>>, state |-> "campaign", votes |-> <<>>, nextSendLsn |-> (a1 :> NULL @@ a2 :> NULL), termHistory |-> <<>>]),elected_history |-> <<2>>])
    >>
----


=============================================================================

---- MODULE MCProposerAcceptorReconfig_TEConstants ----
EXTENDS MCProposerAcceptorReconfig

CONSTANTS p1, p2, a1, a2

=============================================================================

---- CONFIG MCProposerAcceptorReconfig_TTrace_1791167867 ----
CONSTANTS
    NULL = NULL
    proposers = { p1 , p2 }
    acceptors = { a1 , a2 }
    max_term = 2
    max_entries = 2
    max_generation = 3
    p1 = p1
    a1 = a1
    NULL = NULL
    p2 = p2
    a2 = a2

INVARIANT
    _inv

CHECK_DEADLOCK
    \* CHECK_DEADLOCK off because of PROPERTY or INVARIANT above.
    FALSE

INIT
    _init

NEXT
    _next

CONSTANT
    _TETrace <- _trace

ALIAS
    _expression
=============================================================================
\* Generated on Mon Oct 05 02:37:51 UTC 2026