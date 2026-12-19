//! The ghost-log layer with an EXPLICIT SWAP engine -- the specimen where
//! commutativity genuinely fails and the serialization proof must move
//! entries one position at a time.
//!
//! Why the batch example's shortcut is dead here: `Add` (a balance delta)
//! and `Settle` (transfer the whole balance out and CLEAR it) do not
//! commute -- from 0, [Add 5; Settle] transfers 5 and ends at 0, while
//! [Settle; Add 5] transfers 0 and ends at 5 (`lemma_add_settle_no_commute`
//! proves the non-commutation is real). So replay does NOT factor through
//! any order-insensitive summary, and `lemma_replay_factors` cannot exist.
//!
//! What replaces it -- the mover apparatus (Lipton):
//! - the MOVER TABLE: `Send` and `Close` commute with every entry
//!   (`lemma_apply_mover_commute`); `Add` and `Settle` are non-movers and
//!   do not commute with each other;
//! - the EXPLICIT SWAP LOOP: `lemma_mover_past_block` bubbles one mover
//!   across a whole block, one adjacent exchange per induction step;
//! - SERIALIZATION: `theorem_log_refines` picks the group of the LAST
//!   non-mover (everything to its right is movers by construction),
//!   bubbles that group's movers into a contiguous tail block
//!   (`lemma_serialize_suffix`), peels it as one atomic action, recurses.
//!   The serialization order is FORCED by the data: the real order of the
//!   non-movers (Add vs Settle) is exactly the serial order of their
//!   actions.
//!
//! `Settle(g, amt)` records the amount actually observed; `settle_accurate`
//! ties the record to the balance at the entry's true position, and the
//! peel transfers it to the serial position because movers are
//! balance-neutral (`lemma_movers_balance_neutral`).

use crate::examples::deposit_settle::spec::*;
use vstd::multiset::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------
// Entries
// ---------------------------------------------------------------

pub enum Label {
    Deposit(int),
    Settle(int),
}

pub enum Entry {
    /// Balance delta (a deposit's write).
    Add(int, int),
    /// Emit a message.
    Send(int, BMsg),
    /// Transfer out the whole balance (recorded amount) and clear it.
    Settle(int, int),
    /// Close group g, claiming the labelled action.
    Close(int, Label),
}

pub open spec fn group_of(e: Entry) -> int {
    match e {
        Entry::Add(g, _) => g,
        Entry::Send(g, _) => g,
        Entry::Settle(g, _) => g,
        Entry::Close(g, _) => g,
    }
}

/// The mover table's two-sided movers: they commute with EVERYTHING.
/// `Add` and `Settle` are the non-movers (they conflict with each other).
pub open spec fn is_mover(e: Entry) -> bool {
    e is Send || e is Close
}

pub open spec fn send_msg(e: Entry) -> BMsg {
    match e {
        Entry::Send(_, m) => m,
        _ => arbitrary(),
    }
}

pub open spec fn settle_amt(e: Entry) -> int {
    match e {
        Entry::Settle(_, amt) => amt,
        _ => arbitrary(),
    }
}

pub open spec fn close_label(e: Entry) -> Label {
    match e {
        Entry::Close(_, l) => l,
        _ => arbitrary(),
    }
}

// ---------------------------------------------------------------
// Replay
// ---------------------------------------------------------------

pub open spec fn apply_entry(s: BankState, e: Entry) -> BankState {
    match e {
        Entry::Add(_, d) => BankState { balance: s.balance + d, ..s },
        Entry::Send(_, m) => BankState { sent: s.sent.insert(m), ..s },
        Entry::Settle(_, amt) => BankState {
            balance: 0,
            sent: s.sent.insert(BMsg::Transfer { amount: amt }),
        },
        Entry::Close(_, _) => s,
    }
}

/// Fold a log from an arbitrary start state.
pub open spec fn replay_from(s: BankState, log: Seq<Entry>) -> BankState
    decreases log.len(),
{
    if log.len() == 0 {
        s
    } else {
        apply_entry(replay_from(s, log.drop_last()), log.last())
    }
}

pub open spec fn replay(log: Seq<Entry>) -> BankState {
    replay_from(init_state(), log)
}

pub proof fn lemma_replay_from_concat(s: BankState, a: Seq<Entry>, b: Seq<Entry>)
    ensures
        replay_from(s, a + b) == replay_from(replay_from(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_replay_from_concat(s, a, b.drop_last());
    }
}

/// Non-vacuity: the non-commutation is real. This is the fact that kills
/// any `lemma_replay_factors` for this entry vocabulary.
pub proof fn lemma_add_settle_no_commute()
    ensures
        apply_entry(apply_entry(init_state(), Entry::Add(0, 5)), Entry::Settle(1, 5)).balance
            == 0,
        apply_entry(apply_entry(init_state(), Entry::Settle(1, 5)), Entry::Add(0, 5)).balance
            == 5,
{
}

// ---------------------------------------------------------------
// Projection and erasure
// ---------------------------------------------------------------

pub open spec fn proj(log: Seq<Entry>, g: int) -> Seq<Entry>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::<Entry>::empty()
    } else if group_of(log.last()) == g {
        proj(log.drop_last(), g).push(log.last())
    } else {
        proj(log.drop_last(), g)
    }
}

pub open spec fn erase_group(log: Seq<Entry>, g: int) -> Seq<Entry>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::<Entry>::empty()
    } else if group_of(log.last()) == g {
        erase_group(log.drop_last(), g)
    } else {
        erase_group(log.drop_last(), g).push(log.last())
    }
}

pub proof fn lemma_proj_push(log: Seq<Entry>, e: Entry)
    ensures
        proj(log.push(e), group_of(e)) == proj(log, group_of(e)).push(e),
        forall|g2: int| #![auto]
            g2 != group_of(e) ==> proj(log.push(e), g2) == proj(log, g2),
{
    let pushed = log.push(e);
    assert(pushed.drop_last() =~= log);
    assert(pushed.last() == e);
    assert forall|g2: int| #![auto]
        g2 != group_of(e) implies proj(pushed, g2) == proj(log, g2) by {
    }
}

pub proof fn lemma_proj_concat(a: Seq<Entry>, b: Seq<Entry>, g: int)
    ensures
        proj(a + b, g) == proj(a, g) + proj(b, g),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(proj(a, g) + proj(b, g) =~= proj(a, g));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_proj_concat(a, b.drop_last(), g);
        if group_of(b.last()) == g {
            assert(proj(a, g) + proj(b.drop_last(), g).push(b.last())
                =~= (proj(a, g) + proj(b.drop_last(), g)).push(b.last()));
        }
    }
}

pub proof fn lemma_erase_concat(a: Seq<Entry>, b: Seq<Entry>, g: int)
    ensures
        erase_group(a + b, g) == erase_group(a, g) + erase_group(b, g),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(erase_group(a, g) + erase_group(b, g) =~= erase_group(a, g));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_erase_concat(a, b.drop_last(), g);
        if group_of(b.last()) != g {
            assert(erase_group(a, g) + erase_group(b.drop_last(), g).push(b.last())
                =~= (erase_group(a, g) + erase_group(b.drop_last(), g)).push(b.last()));
        }
    }
}

pub proof fn lemma_proj_empty_erase_id(log: Seq<Entry>, g: int)
    requires
        proj(log, g).len() == 0,
    ensures
        erase_group(log, g) == log,
    decreases log.len(),
{
    if log.len() > 0 {
        if group_of(log.last()) == g {
            assert(proj(log, g).len() > 0);
        } else {
            lemma_proj_empty_erase_id(log.drop_last(), g);
            assert(erase_group(log.drop_last(), g).push(log.last()) =~= log);
        }
    }
}

pub proof fn lemma_proj_erase(log: Seq<Entry>, g: int, g2: int)
    requires
        g2 != g,
    ensures
        proj(erase_group(log, g), g2) == proj(log, g2),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_proj_erase(log.drop_last(), g, g2);
        if group_of(log.last()) != g {
            lemma_proj_push(erase_group(log.drop_last(), g), log.last());
        }
    }
}

pub proof fn lemma_proj_erase_self(log: Seq<Entry>, g: int)
    ensures
        proj(erase_group(log, g), g) == Seq::<Entry>::empty(),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_proj_erase_self(log.drop_last(), g);
        if group_of(log.last()) != g {
            lemma_proj_push(erase_group(log.drop_last(), g), log.last());
        }
    }
}

pub proof fn lemma_erase_len(log: Seq<Entry>, g: int)
    ensures
        erase_group(log, g).len() + proj(log, g).len() == log.len(),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_erase_len(log.drop_last(), g);
    }
}

/// The head of a projection is the sequence head when it matches.
pub proof fn lemma_proj_head(s_seq: Seq<Entry>, g: int)
    requires
        s_seq.len() > 0,
        group_of(s_seq[0]) == g,
    ensures
        proj(s_seq, g).len() > 0,
        proj(s_seq, g)[0] == s_seq[0],
    decreases s_seq.len(),
{
    if s_seq.len() == 1 {
        assert(s_seq.drop_last() =~= Seq::<Entry>::empty());
        assert(s_seq.last() == s_seq[0]);
    } else {
        let dl = s_seq.drop_last();
        assert(dl[0] == s_seq[0]);
        lemma_proj_head(dl, g);
    }
}

// ---------------------------------------------------------------
// Refinement conditions
// ---------------------------------------------------------------

pub open spec fn dep_shape(g: int, v: int) -> Seq<Entry> {
    seq![
        Entry::Add(g, v),
        Entry::Send(g, BMsg::Ack { amount: v }),
        Entry::Close(g, Label::Deposit(v)),
    ]
}

pub open spec fn settle_shape(g: int, amt: int) -> Seq<Entry> {
    seq![Entry::Settle(g, amt), Entry::Close(g, Label::Settle(amt))]
}

pub open spec fn group_closed(log: Seq<Entry>, g: int) -> bool {
    let p = proj(log, g);
    p.len() > 0 && p.last() is Close
}

/// A closed group's projection is EXACTLY the shape of one atomic action.
pub open spec fn group_refines(log: Seq<Entry>, g: int) -> bool {
    let p = proj(log, g);
    &&& p.len() > 0
    &&& p.last() is Close
    &&& match close_label(p.last()) {
        Label::Deposit(v) => v > 0 && p == dep_shape(g, v),
        Label::Settle(amt) => p == settle_shape(g, amt),
    }
}

/// Every recorded settlement amount is the balance at its TRUE position.
/// This is what the instrumentation guarantees when it appends the entry
/// (coupling: the recorded amount IS the balance at that moment), and
/// what the serialization converts into the amount at the SERIAL position.
pub open spec fn settle_accurate(log: Seq<Entry>) -> bool {
    forall|i: int| #![auto]
        0 <= i < log.len() && log[i] is Settle
            ==> settle_amt(log[i]) == replay(log.take(i)).balance
}

pub open spec fn log_inv(log: Seq<Entry>) -> bool {
    &&& forall|g: int| #![auto] group_closed(log, g) ==> group_refines(log, g)
    &&& settle_accurate(log)
}

pub open spec fn fully_closed(log: Seq<Entry>) -> bool {
    forall|g: int| #![auto] proj(log, g).len() > 0 ==> group_closed(log, g)
}

// ---------------------------------------------------------------
// Push lemmas (what the instrumentation calls)
// ---------------------------------------------------------------

/// Appending a non-Close entry. A `Settle` push must record the true
/// balance -- that is the accuracy obligation, discharged by coupling.
pub proof fn lemma_push_non_close(log: Seq<Entry>, e: Entry)
    requires
        log_inv(log),
        !(e is Close),
        e is Settle ==> settle_amt(e) == replay(log).balance,
    ensures
        log_inv(log.push(e)),
        replay(log.push(e)) == apply_entry(replay(log), e),
        proj(log.push(e), group_of(e)) == proj(log, group_of(e)).push(e),
        forall|g2: int| #![auto]
            g2 != group_of(e) ==> proj(log.push(e), g2) == proj(log, g2),
{
    let pushed = log.push(e);
    let g = group_of(e);
    assert(pushed.drop_last() =~= log);
    lemma_proj_push(log, e);
    assert forall|g2: int| #![auto]
        group_closed(pushed, g2) implies group_refines(pushed, g2) by {
        if g2 == g {
            assert(proj(pushed, g2).last() == e);
            assert(false);
        } else {
            assert(proj(pushed, g2) == proj(log, g2));
            assert(group_refines(log, g2));
        }
    }
    assert forall|i: int| #![auto]
        0 <= i < pushed.len() && pushed[i] is Settle
            implies settle_amt(pushed[i]) == replay(pushed.take(i)).balance by {
        if i < log.len() {
            assert(pushed[i] == log[i]);
            assert(pushed.take(i) =~= log.take(i));
        } else {
            assert(pushed[i] == e);
            assert(pushed.take(i) =~= log);
        }
    }
}

/// Closing a group: the caller supplies the group's exact shape so far.
pub proof fn lemma_push_close(log: Seq<Entry>, g: int, label: Label)
    requires
        log_inv(log),
        match label {
            Label::Deposit(v) => v > 0 && proj(log, g) == seq![
                Entry::Add(g, v),
                Entry::Send(g, BMsg::Ack { amount: v }),
            ],
            Label::Settle(amt) => proj(log, g) == seq![Entry::Settle(g, amt)],
        },
    ensures
        log_inv(log.push(Entry::Close(g, label))),
        group_closed(log.push(Entry::Close(g, label)), g),
        replay(log.push(Entry::Close(g, label))) == replay(log),
        proj(log.push(Entry::Close(g, label)), g)
            == proj(log, g).push(Entry::Close(g, label)),
        forall|g2: int| #![auto]
            g2 != g ==> proj(log.push(Entry::Close(g, label)), g2) == proj(log, g2),
{
    let e = Entry::Close(g, label);
    let pushed = log.push(e);
    assert(pushed.drop_last() =~= log);
    lemma_proj_push(log, e);
    let p2 = proj(log, g).push(e);
    assert(group_refines(pushed, g)) by {
        match label {
            Label::Deposit(v) => {
                assert(p2 =~= dep_shape(g, v));
            },
            Label::Settle(amt) => {
                assert(p2 =~= settle_shape(g, amt));
            },
        }
    }
    assert forall|g2: int| #![auto]
        group_closed(pushed, g2) implies group_refines(pushed, g2) by {
        if g2 != g {
            assert(proj(pushed, g2) == proj(log, g2));
            assert(group_refines(log, g2));
        }
    }
    assert forall|i: int| #![auto]
        0 <= i < pushed.len() && pushed[i] is Settle
            implies settle_amt(pushed[i]) == replay(pushed.take(i)).balance by {
        if i < log.len() {
            assert(pushed[i] == log[i]);
            assert(pushed.take(i) =~= log.take(i));
        }
    }
}

pub proof fn lemma_empty_log_inv()
    ensures
        log_inv(Seq::<Entry>::empty()),
        forall|g: int| #![auto] proj(Seq::<Entry>::empty(), g) == Seq::<Entry>::empty(),
{
    assert forall|g: int| #![auto]
        proj(Seq::<Entry>::empty(), g) == Seq::<Entry>::empty() by {
    }
    assert forall|g: int| #![auto]
        group_closed(Seq::<Entry>::empty(), g)
            implies group_refines(Seq::<Entry>::empty(), g) by {
        assert(false);
    }
}

// ---------------------------------------------------------------
// The mover apparatus: THE EXPLICIT SWAP
// ---------------------------------------------------------------

/// The mover table, state level: a mover exchanges with ANY entry.
/// (The absent cells are real: Add/Settle vs Settle do not commute --
/// `lemma_add_settle_no_commute`.)
pub proof fn lemma_apply_mover_commute(s: BankState, e: Entry, b: Entry)
    requires
        is_mover(e),
    ensures
        apply_entry(apply_entry(s, e), b) == apply_entry(apply_entry(s, b), e),
{
    match (e, b) {
        (Entry::Send(_, m1), Entry::Send(_, m2)) => {
            assert(s.sent.insert(m1).insert(m2) =~= s.sent.insert(m2).insert(m1));
        },
        (Entry::Send(_, m1), Entry::Settle(_, amt)) => {
            assert(s.sent.insert(m1).insert(BMsg::Transfer { amount: amt })
                =~= s.sent.insert(BMsg::Transfer { amount: amt }).insert(m1));
        },
        _ => {},
    }
}

/// THE SWAP LOOP: bubble one mover across a whole block, one adjacent
/// exchange per induction step. This is the operation the batch example
/// never needed and this example cannot avoid.
pub proof fn lemma_mover_past_block(s: BankState, e: Entry, block: Seq<Entry>)
    requires
        is_mover(e),
    ensures
        replay_from(apply_entry(s, e), block) == apply_entry(replay_from(s, block), e),
    decreases block.len(),
{
    if block.len() > 0 {
        lemma_mover_past_block(s, e, block.drop_last());
        lemma_apply_mover_commute(replay_from(s, block.drop_last()), e, block.last());
    }
}

/// Movers never touch the balance.
pub proof fn lemma_movers_balance_neutral(s: BankState, block: Seq<Entry>)
    requires
        forall|j: int| 0 <= j < block.len() ==> is_mover(#[trigger] block[j]),
    ensures
        replay_from(s, block).balance == s.balance,
    decreases block.len(),
{
    if block.len() > 0 {
        lemma_movers_balance_neutral(s, block.drop_last());
    }
}

pub proof fn lemma_erase_all_movers(s_seq: Seq<Entry>, g: int)
    requires
        forall|j: int|
            0 <= j < s_seq.len() && group_of(#[trigger] s_seq[j]) != g
                ==> is_mover(s_seq[j]),
    ensures
        forall|j: int|
            0 <= j < erase_group(s_seq, g).len()
                ==> is_mover(#[trigger] erase_group(s_seq, g)[j]),
    decreases s_seq.len(),
{
    if s_seq.len() > 0 {
        let dl = s_seq.drop_last();
        assert forall|j: int|
            0 <= j < dl.len() && group_of(#[trigger] dl[j]) != g
                implies is_mover(dl[j]) by {
            assert(dl[j] == s_seq[j]);
        }
        lemma_erase_all_movers(dl, g);
        if group_of(s_seq.last()) != g {
            assert(is_mover(s_seq.last()));
            assert forall|j: int|
                0 <= j < erase_group(s_seq, g).len()
                    implies is_mover(#[trigger] erase_group(s_seq, g)[j]) by {
                if j < erase_group(dl, g).len() {
                    assert(erase_group(s_seq, g)[j] == erase_group(dl, g)[j]);
                } else {
                    assert(erase_group(s_seq, g)[j] == s_seq.last());
                }
            }
        }
    }
}

pub proof fn lemma_proj_all_movers(log: Seq<Entry>, g: int)
    requires
        forall|i: int| 0 <= i < log.len() ==> is_mover(#[trigger] log[i]),
    ensures
        forall|i: int|
            0 <= i < proj(log, g).len() ==> is_mover(#[trigger] proj(log, g)[i]),
    decreases log.len(),
{
    if log.len() > 0 {
        let dl = log.drop_last();
        assert forall|i: int| 0 <= i < dl.len() implies is_mover(#[trigger] dl[i]) by {
            assert(dl[i] == log[i]);
        }
        lemma_proj_all_movers(dl, g);
        if group_of(log.last()) == g {
            assert forall|i: int|
                0 <= i < proj(log, g).len() implies is_mover(#[trigger] proj(log, g)[i]) by {
                if i < proj(dl, g).len() {
                    assert(proj(log, g)[i] == proj(dl, g)[i]);
                } else {
                    assert(proj(log, g)[i] == log.last());
                }
            }
        }
    }
}

// ---------------------------------------------------------------
// Serialization
// ---------------------------------------------------------------

/// Serialize a suffix whose foreign entries are all movers: bubble them
/// out so the group's entries form a contiguous tail block. Replay is
/// preserved because every individual exchange is a legal mover swap.
pub proof fn lemma_serialize_suffix(s0: BankState, s_seq: Seq<Entry>, g: int)
    requires
        forall|j: int|
            0 <= j < s_seq.len() && group_of(#[trigger] s_seq[j]) != g
                ==> is_mover(s_seq[j]),
    ensures
        replay_from(s0, s_seq)
            == replay_from(s0, erase_group(s_seq, g) + proj(s_seq, g)),
    decreases s_seq.len(),
{
    if s_seq.len() == 0 {
        assert(erase_group(s_seq, g) + proj(s_seq, g) =~= s_seq);
    } else {
        let dl = s_seq.drop_last();
        let e = s_seq.last();
        assert forall|j: int|
            0 <= j < dl.len() && group_of(#[trigger] dl[j]) != g
                implies is_mover(dl[j]) by {
            assert(dl[j] == s_seq[j]);
        }
        lemma_serialize_suffix(s0, dl, g);
        let ed = erase_group(dl, g);
        let pd = proj(dl, g);
        if group_of(e) == g {
            // The group's own entry extends the tail block.
            assert(ed + pd.push(e) =~= (ed + pd).push(e));
            assert((ed + pd).push(e).drop_last() =~= ed + pd);
        } else {
            // A foreign mover: bubble it left across the tail block.
            assert(is_mover(e));
            assert(ed.push(e) + pd =~= ed + (seq![e] + pd));
            lemma_replay_from_concat(s0, ed, seq![e] + pd);
            let rpe = replay_from(s0, ed);
            lemma_replay_from_concat(rpe, seq![e], pd);
            assert(replay_from(rpe, seq![e]) == apply_entry(rpe, e)) by {
                assert(seq![e].drop_last() =~= Seq::<Entry>::empty());
                assert(seq![e].last() == e);
                assert(replay_from(rpe, Seq::<Entry>::empty()) == rpe);
            }
            lemma_mover_past_block(rpe, e, pd);
            lemma_replay_from_concat(s0, ed, pd);
        }
    }
}

/// Position of the last non-mover entry, or -1 if all entries are movers.
pub open spec fn last_nonmover(log: Seq<Entry>) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        -1int
    } else if !is_mover(log.last()) {
        log.len() - 1
    } else {
        last_nonmover(log.drop_last())
    }
}

pub proof fn lemma_last_nonmover_props(log: Seq<Entry>)
    ensures
        -1 <= last_nonmover(log) < log.len(),
        forall|j: int|
            last_nonmover(log) < j < log.len() ==> is_mover(#[trigger] log[j]),
        last_nonmover(log) >= 0 ==> !is_mover(log[last_nonmover(log)]),
    decreases log.len(),
{
    if log.len() > 0 && is_mover(log.last()) {
        let dl = log.drop_last();
        lemma_last_nonmover_props(dl);
        assert forall|j: int|
            last_nonmover(log) < j < log.len() implies is_mover(#[trigger] log[j]) by {
            if j < log.len() - 1 {
                assert(dl[j] == log[j]);
            }
        }
    }
}

/// Any entry's group has a non-empty projection.
pub proof fn lemma_proj_pos(log: Seq<Entry>, i: int)
    requires
        0 <= i < log.len(),
    ensures
        proj(log, group_of(log[i])).len() > 0,
    decreases log.len(),
{
    if i == log.len() - 1 {
        assert(proj(log, group_of(log[i]))
            == proj(log.drop_last(), group_of(log[i])).push(log.last()));
    } else {
        let dl = log.drop_last();
        assert(dl[i] == log[i]);
        lemma_proj_pos(dl, i);
    }
}

// ---------------------------------------------------------------
// The serialized form and its trace
// ---------------------------------------------------------------

/// The materialized serial form of the log: groups concatenated in
/// anchor order (each group's entries contiguous). This is the ghost
/// witness the swap machinery justifies -- and the artifact a runtime
/// validator would hand back ("your interleaved execution is equivalent
/// to this serial history").
pub open spec fn serialized(log: Seq<Entry>) -> Seq<Entry>
    decreases log.len()
    via serialized_decreases
{
    if last_nonmover(log) < 0 {
        log
    } else {
        let m = group_of(log[last_nonmover(log)]);
        serialized(erase_group(log, m)) + proj(log, m)
    }
}

#[verifier::decreases_by]
proof fn serialized_decreases(log: Seq<Entry>) {
    if last_nonmover(log) >= 0 {
        lemma_last_nonmover_props(log);
        let k = last_nonmover(log);
        lemma_proj_pos(log, k);
        lemma_erase_len(log, group_of(log[k]));
    }
}

/// The state trajectory the log induces, read off the SERIAL order:
/// one state per peeled group. The counterpart of the contiguous
/// world's `trace_of` -- but its interior states are LOGICAL time
/// (states of the serial story), not prefixes of the real log: with
/// interleaving they may never have existed at any real moment.
pub open spec fn serial_trace(log: Seq<Entry>) -> Seq<BankState>
    decreases log.len()
    via serial_trace_decreases
{
    if last_nonmover(log) < 0 {
        seq![replay(log)]
    } else {
        let m = group_of(log[last_nonmover(log)]);
        serial_trace(erase_group(log, m)).push(replay(log))
    }
}

#[verifier::decreases_by]
proof fn serial_trace_decreases(log: Seq<Entry>) {
    if last_nonmover(log) >= 0 {
        lemma_last_nonmover_props(log);
        let k = last_nonmover(log);
        lemma_proj_pos(log, k);
        lemma_erase_len(log, group_of(log[k]));
    }
}

/// A behavior of the spec: starts at the initial state, every step is
/// one atomic action.
pub open spec fn is_behavior(tr: Seq<BankState>) -> bool {
    &&& tr.len() > 0
    &&& tr[0] == init_state()
    &&& forall|i: int| 0 <= i < tr.len() - 1 ==> LNext(#[trigger] tr[i], tr[i + 1])
}

// ---------------------------------------------------------------
// The refinement target
// ---------------------------------------------------------------

pub open spec fn reachable_n(s: BankState, n: nat) -> bool
    decreases n,
{
    if n == 0 {
        s == init_state()
    } else {
        exists|prev: BankState| #![auto]
            reachable_n(prev, (n - 1) as nat) && LNext(prev, s)
    }
}

pub open spec fn reachable(s: BankState) -> bool {
    exists|n: nat| #![auto] reachable_n(s, n)
}

pub proof fn lemma_reachable_init()
    ensures
        reachable(init_state()),
{
    assert(reachable_n(init_state(), 0));
}

pub proof fn lemma_reachable_step(prev: BankState, s: BankState)
    requires
        reachable(prev),
        LNext(prev, s),
    ensures
        reachable(s),
{
    let n = choose|n: nat| reachable_n(prev, n);
    let m: nat = n + 1;
    assert(reachable_n(prev, (m - 1) as nat) && LNext(prev, s));
    assert(reachable_n(s, m));
}

// ---------------------------------------------------------------
// Shape replays
// ---------------------------------------------------------------

pub proof fn lemma_replay_dep_shape(s: BankState, g: int, v: int)
    ensures
        replay_from(s, dep_shape(g, v)) == (BankState {
            balance: s.balance + v,
            sent: s.sent.insert(BMsg::Ack { amount: v }),
        }),
{
    let e1 = Entry::Add(g, v);
    let e2 = Entry::Send(g, BMsg::Ack { amount: v });
    let e3 = Entry::Close(g, Label::Deposit(v));
    let d = dep_shape(g, v);
    let d2 = seq![e1, e2];
    let d1 = seq![e1];
    assert(d.drop_last() =~= d2);
    assert(d.last() == e3);
    assert(d2.drop_last() =~= d1);
    assert(d2.last() == e2);
    assert(d1.drop_last() =~= Seq::<Entry>::empty());
    assert(d1.last() == e1);
    assert(replay_from(s, Seq::<Entry>::empty()) == s);
    assert(replay_from(s, d1) == apply_entry(s, e1));
    assert(replay_from(s, d2) == apply_entry(replay_from(s, d1), e2));
    assert(replay_from(s, d) == apply_entry(replay_from(s, d2), e3));
}

pub proof fn lemma_replay_settle_shape(s: BankState, g: int, amt: int)
    ensures
        replay_from(s, settle_shape(g, amt)) == (BankState {
            balance: 0,
            sent: s.sent.insert(BMsg::Transfer { amount: amt }),
        }),
{
    let e1 = Entry::Settle(g, amt);
    let e2 = Entry::Close(g, Label::Settle(amt));
    let d = settle_shape(g, amt);
    let d1 = seq![e1];
    assert(d.drop_last() =~= d1);
    assert(d.last() == e2);
    assert(d1.drop_last() =~= Seq::<Entry>::empty());
    assert(d1.last() == e1);
    assert(replay_from(s, Seq::<Entry>::empty()) == s);
    assert(replay_from(s, d1) == apply_entry(s, e1));
    assert(replay_from(s, d) == apply_entry(replay_from(s, d1), e2));
}

// ---------------------------------------------------------------
// THE SERIALIZATION THEOREM
// ---------------------------------------------------------------

/// A log whose closed groups each match an action shape, whose settle
/// records are position-accurate, and which is fully closed, replays to a
/// spec-reachable state -- REGARDLESS of how the non-commuting groups
/// interleave. The serial order is dictated by the data: the real order
/// of the non-movers.
pub proof fn theorem_log_refines(log: Seq<Entry>)
    requires
        log_inv(log),
        fully_closed(log),
    ensures
        reachable(replay(log)),
        is_behavior(serial_trace(log)),
        serial_trace(log).last() == replay(log),
        replay(serialized(log)) == replay(log),
    decreases log.len(),
{
    if log.len() == 0 {
        lemma_reachable_init();
        assert(serial_trace(log) == seq![replay(log)]);
        assert(serial_trace(log)[0] == init_state());
        assert(is_behavior(serial_trace(log))) by {
            assert forall|i: int|
                0 <= i < serial_trace(log).len() - 1
                    implies LNext(#[trigger] serial_trace(log)[i], serial_trace(log)[i + 1]) by {
            }
        }
        assert(serialized(log) == log);
    } else {
        let k = last_nonmover(log);
        lemma_last_nonmover_props(log);
        if k < 0 {
            // All entries are movers -- impossible: the last entry's
            // group is closed, and both action shapes start with a
            // non-mover.
            let ge = group_of(log.last());
            assert(proj(log, ge).len() > 0) by {
                assert(proj(log, ge) == proj(log.drop_last(), ge).push(log.last()));
            }
            assert(group_closed(log, ge));
            assert(group_refines(log, ge));
            lemma_proj_all_movers(log, ge);
            let pe = proj(log, ge);
            match close_label(pe.last()) {
                Label::Deposit(v) => {
                    assert(pe[0] == Entry::Add(ge, v));
                    assert(is_mover(pe[0]));
                    assert(false);
                },
                Label::Settle(amt) => {
                    assert(pe[0] == Entry::Settle(ge, amt));
                    assert(is_mover(pe[0]));
                    assert(false);
                },
            }
        }
        assert(0 <= k < log.len());
        let m = group_of(log[k]);
        let p_seq = log.take(k);
        let s_seq = log.skip(k);
        assert(p_seq + s_seq =~= log);

        // The projection decomposes; the group's head is log[k].
        lemma_proj_concat(p_seq, s_seq, m);
        assert(s_seq[0] == log[k]);
        lemma_proj_head(s_seq, m);
        let pm = proj(log, m);
        assert(pm == proj(p_seq, m) + proj(s_seq, m));
        assert(pm.len() > 0);
        assert(group_closed(log, m));
        assert(group_refines(log, m));

        // No entries of m before k: otherwise log[k] would sit at a
        // positive index of the shape, but shapes have movers there.
        let np = proj(p_seq, m).len() as int;
        assert(pm[np] == proj(s_seq, m)[0]);
        assert(pm[np] == log[k]);
        assert(!is_mover(log[k]));
        match close_label(pm.last()) {
            Label::Deposit(v) => {
                assert(pm == dep_shape(m, v));
                if np >= 1 {
                    assert(is_mover(pm[np]));
                    assert(false);
                }
            },
            Label::Settle(amt) => {
                assert(pm == settle_shape(m, amt));
                if np >= 1 {
                    assert(is_mover(pm[np]));
                    assert(false);
                }
            },
        }
        assert(np == 0);
        assert(proj(p_seq, m) =~= Seq::<Entry>::empty());
        assert(pm == proj(s_seq, m));
        assert(pm[0] == log[k]);

        // Every foreign entry of the suffix is a mover.
        assert forall|j: int|
            0 <= j < s_seq.len() && group_of(#[trigger] s_seq[j]) != m
                implies is_mover(s_seq[j]) by {
            assert(s_seq[j] == log[k + j]);
            if j > 0 {
                assert(is_mover(log[k + j]));
            }
        }

        // Serialize: bubble m's movers into a contiguous tail block.
        let rp = replay_from(init_state(), p_seq);
        lemma_replay_from_concat(init_state(), p_seq, s_seq);
        lemma_serialize_suffix(rp, s_seq, m);
        let es = erase_group(s_seq, m);
        lemma_replay_from_concat(rp, es, proj(s_seq, m));

        // The peeled remainder.
        let sub = erase_group(log, m);
        lemma_erase_concat(p_seq, s_seq, m);
        lemma_proj_empty_erase_id(p_seq, m);
        assert(sub == p_seq + es);
        lemma_replay_from_concat(init_state(), p_seq, es);
        assert(replay(sub) == replay_from(rp, es));
        assert(replay(log) == replay_from(replay(sub), pm));

        // Invariants transfer to the remainder.
        lemma_erase_len(log, m);
        assert(sub.len() < log.len());
        lemma_erase_all_movers(s_seq, m);
        assert(log_inv(sub)) by {
            assert forall|g2: int| #![auto]
                group_closed(sub, g2) implies group_refines(sub, g2) by {
                if g2 == m {
                    lemma_proj_erase_self(log, m);
                    assert(false);
                } else {
                    lemma_proj_erase(log, m, g2);
                    assert(group_closed(log, g2));
                    assert(group_refines(log, g2));
                }
            }
            assert forall|i: int| #![auto]
                0 <= i < sub.len() && sub[i] is Settle
                    implies settle_amt(sub[i]) == replay(sub.take(i)).balance by {
                if i < p_seq.len() {
                    assert(sub[i] == p_seq[i]);
                    assert(p_seq[i] == log[i]);
                    assert(sub.take(i) =~= log.take(i));
                    assert(log[i] is Settle);
                } else {
                    assert(sub[i] == es[i - p_seq.len()]);
                    assert(is_mover(es[i - p_seq.len()]));
                    assert(false);
                }
            }
        }
        assert(fully_closed(sub)) by {
            assert forall|g2: int| #![auto]
                proj(sub, g2).len() > 0 implies group_closed(sub, g2) by {
                if g2 == m {
                    lemma_proj_erase_self(log, m);
                    assert(false);
                } else {
                    lemma_proj_erase(log, m, g2);
                    assert(group_closed(log, g2));
                }
            }
        }
        theorem_log_refines(sub);

        // Append the peeled group as one atomic step.
        match close_label(pm.last()) {
            Label::Deposit(v) => {
                lemma_replay_dep_shape(replay(sub), m, v);
                assert(LDeposit(replay(sub), replay(log), v));
                assert(LNext(replay(sub), replay(log)));
                lemma_reachable_step(replay(sub), replay(log));
            },
            Label::Settle(amt) => {
                lemma_replay_settle_shape(replay(sub), m, amt);
                // The recorded amount equals the balance at the SERIAL
                // position: accuracy gives it at the true position, and
                // the erased suffix is all movers -- balance-neutral.
                assert(log[k] is Settle);
                assert(settle_amt(log[k]) == amt);
                assert(settle_amt(log[k]) == replay(log.take(k)).balance);
                assert(replay(log.take(k)) == rp);
                lemma_movers_balance_neutral(rp, es);
                assert(replay(sub).balance == rp.balance);
                assert(LSettle(replay(sub), replay(log)));
                assert(LNext(replay(sub), replay(log)));
                lemma_reachable_step(replay(sub), replay(log));
            },
        }

        // -- serial form and trace assembly --
        assert(serialized(log) == serialized(sub) + proj(log, m));
        assert(serial_trace(log) == serial_trace(sub).push(replay(log)));
        lemma_replay_from_concat(init_state(), serialized(sub), proj(log, m));
        assert(replay(serialized(log)) == replay_from(replay(serialized(sub)), proj(log, m)));
        assert(replay(serialized(sub)) == replay(sub));
        assert(replay(serialized(log)) == replay(log));

        let tp = serial_trace(sub);
        let t = serial_trace(log);
        assert(t.len() == tp.len() + 1);
        assert(t[0] == tp[0]);
        assert(tp.last() == replay(sub));
        assert(LNext(replay(sub), replay(log)));
        assert(is_behavior(t)) by {
            assert forall|i: int|
                0 <= i < t.len() - 1 implies LNext(#[trigger] t[i], t[i + 1]) by {
                if i < tp.len() - 1 {
                    assert(t[i] == tp[i]);
                    assert(t[i + 1] == tp[i + 1]);
                } else {
                    assert(i == tp.len() - 1);
                    assert(t[i] == tp[tp.len() - 1]);
                    assert(t[i + 1] == replay(log));
                }
            }
        }
        assert(t.last() == replay(log));
    }
}

} // verus!
