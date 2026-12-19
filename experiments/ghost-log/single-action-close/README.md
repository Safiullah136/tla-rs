# Closing One Action at a Time with Tickets

This experiment uses ghost tickets to connect effects produced across functions. When a concrete state
change or output occurs, the code appends a raw log record and registers its position in a ticket ledger.
To close an operation, the proof retrieves that ticket's effects and shows that they implement one action.
The raw log remains append-only, including effects belonging to other, still-open operations.

This extends the paper's current closing interface. The paper uses `last_boundary` to identify a
contiguous interval that may explain several actions; the shared `ghost_log_core` explains one contiguous
interval as one action. Here, each close certifies one action whose effects may be interleaved with those
of other actions. The most recent raw Close no longer determines where the next action begins.

## Connecting effects across functions

A `Ticket` is a ghost `nat` identifier within the current log. `Book.begin()` allocates it from the
increasing `next` counter. It is neither a global identifier across logs nor an uncopyable linear resource.
When the service calls `tickets::append(H, book, t, event)`, the interface uses the current log length as
the position, appends the raw record, and records its ownership. `tickets::close(H, book, t, action)`
retrieves all positions for that ticket, appends Close, and marks the ticket closed. Neither interface
requires the caller to supply positions.

Two ghost maps connect concrete operations to their tickets:

- `pending_appends[k]` holds the ticket for entry `k`. After the actual `Vec` update, `append_entry` records `Set`, registers its position, and establishes this mapping. `flush_two` calls `append_entry` twice.
- `ack(k)` looks up the ticket using the existing entry index `k`. After adding `Ack(k)` to the real output queue, it appends `Send` and assigns the new position to the same ticket. Recording the data does not record an Ack in advance.
- `query(r)` computes and queues the reply, records `Send`, and creates its ticket. It returns `(bool, Ghost<Ticket>)` and saves `QueryInfo { request: r, at_len }` in `pending_queries` for later closure.

The service exposes `close_append(k)` and `close_query(ticket)`. They obtain all `ids` from the ledger.
The Append label comes from the entry's value; the Query label comes from the saved request. Callers
cannot pass arbitrary record indices or substitute another action label through these interfaces.

The raw `Close` format is unchanged: it stores `action + selected indices`. Tickets and the two maps
form a separate ghost ledger. They neither add tags to ordinary raw effects nor change their order.

## The interleaved execution under test

The two values `x` and `y` are arbitrary `u64`s:

```text
flush_two(x, y)        // Two Sets, each assigned to its own ticket
ack(1)                // Send(Ack(1)), assigned to the first ticket
close_append(1)       // Certify only Append(x)
(ok, ticket_q) = query(1)  // Send(Reply(false)); retain the query ticket
ack(2)                // Send(Ack(2)), assigned to the second ticket
close_append(2)       // Certify only Append(y)
close_query(ticket_q) // Certify only Query(1)
```

After the first Close, the concrete entries and raw replay both contain `[x,y]`, while the certified
action state contains `[x]`. The second `Set` still belongs to an open ticket. Replaying those pending
effects from the certified state reconstructs the full state. Closing the first action requires neither
rolling back concrete state nor rewriting the log.

The example interleaves two Appends' updates and Acks and defers closing a Query. It uses a fixed call
sequence; it does not prove anything about threads, locks, or a scheduler.

[ticket_examples.rs](ticket_examples.rs) also checks identical message contents. Starting from an empty
service, arbitrary `query(r0)` and `query(r1)` calls both return `Reply(true)`, but receive different tickets
that retain their respective request parameters. Closing the second ticket before the first certifies
`Query(r1); Query(r0)` and consumes each original Send exactly once. Ownership comes from tickets, not
from whether the message contents distinguish the operations.

## Step invariants and closure

Every service step preserves three framework obligations:

- `Couple`: the actual entries equal the raw log's state replay. Only `Set` changes that replay.
- `IOMatch`: the actual output queue equals the raw log's `Send` projection, preserving order and multiplicity exactly.
- `LogRefines`: every Close satisfies the single-action `close_ok` condition when appended.

`Server::inv` also maintains two auxiliary invariants. The three framework obligations alone do not
establish correct ticket bookkeeping:

- `Book.wf` assigns every raw effect occurrence to exactly one ticket. Open tickets contain precisely the records not yet certified, and closed records cannot be consumed again.
- `routing` gives tickets their operation-specific meaning. An Append ticket contains that entry's full-prefix snapshot and at most one `Ack(k)`. A Query ticket matches the saved request, the entry count at the time, and the actual reply. The two maps are disjoint and cover all open tickets.

Assigning a valid record to the wrong ticket must therefore fail the service's routing invariant. The Ack
interface also requires that the ticket has not already recorded an Ack, preventing duplicate acknowledgment.

**A ticket establishes ownership, not action validity.** The closure proof still establishes
`can_close_append` or `can_close_query`, which use the ledger's `ids` to check `close_ok`:

1. The selection is nonempty, contains no duplicate positions, and consists entirely of uncertified records.
2. Starting from the preceding certified action state, both the original pending order and “this ticket's group followed by the remaining pending effects” satisfy effect enabling conditions and reach the same result.
3. The selected group implements exactly one valid labeled action, with its corresponding message set.

`scenario.rs` supplies this evidence for the interleaving above. `soundness.rs` proves that remaining
effects are retained in arbitrary histories, consumed positions cannot become available again, and the
certified actions form a valid execution when pending effects are exhausted. These are theorems for the
current toy semantics, not an automatic decomposition algorithm for arbitrary protocols. The experiment
also does not construct a generic plan of successive adjacent exchanges.

## Scope

This approach retains explicit associations: an entry index or returned ghost ticket connects later work
to an existing operation. It does not search an unassociated pool of events for equivalent matching effects.
Another implementation must prove its own association discipline and closure conditions.

Raw `IOMatch` preserves an exact message sequence, but the protocol model used at closure records a
**set of sent messages**. Physical sends occur as `Ack(1), Reply(false), Ack(2)`; certification orders the
actions as `Append(x), Append(y), Query(1)`. The complete-certification theorem compares entries and message
sets. It does not prove refinement of send order, a FIFO network, or the client receive trace. Sets also
ignore multiplicity of identical messages. The service's single-Ack/Reply constraints do not automatically
strengthen the theorem to sequence or multiset equivalence.

The internal `State` used in the reordering proof contains entries and a send set. The paper-style state
`replay` still returns only entries; separate projections expose communication. While effects remain
pending, the certified prefix explains only the closed portion, not the complete observable execution.

Data and outputs use actual `Vec`s, but updates merely model persistence. The experiment does not verify
a disk, `fsync`, crash recovery, network transmission, or message reception. Coupling holds at code-step
boundaries.

## Files and verification

- [lib.rs](lib.rs): raw records, state replay, communication projections, and single-action Close conditions.
- [tickets.rs](tickets.rs): ticket allocation, effect ownership, closure, and ledger invariants.
- [routing.rs](routing.rs): semantic associations between entries/queries and tickets, with preservation lemmas for log growth.
- [implementation.rs](implementation.rs): concrete data and queue operations, ticket maps across functions, and closure interfaces.
- [scenario.rs](scenario.rs): the interleaving for two arbitrary `u64` values and its three closure proofs.
- [ticket_examples.rs](ticket_examples.rs): identical messages assigned to distinct tickets and closed in reverse order.
- [soundness.rs](soundness.rs): the relationship between the raw log, certified actions, and remaining effects.
- [negative.rs](negative.rs): nine rejection theorems covering a missing Ack, repeated consumption, future positions, dependency order, registration after closure, missing registration, incorrect Ack ownership, and ownership by multiple tickets.

Run verification for all modules:

```bash
VERUS_BIN=/home/users/zihao/.local/verus-shim/verus-1004 \
  experiments/ghost-log/single-action-close/verify.sh
```

On 2026-10-25, the command above verified all modules without module or function filters:

```text
verification results:: 68 verified, 0 errors
```

Verification uses `--no-cheating`. The source contains no `assume`, `admit`, or `external_body`; the proof
still relies on Verus and its standard library.
