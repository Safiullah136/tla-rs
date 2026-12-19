//! The ghost-log layer, extended for INTERLEAVED action groups -- the
//! M-in-flight case the single-open-segment log defers.
//!
//! What changes relative to `deposit/log.rs`:
//!
//! - every entry carries a GROUP id: a segment is no longer a contiguous
//!   interval but the PROJECTION of the log onto one group;
//! - writes are recorded as DELTAS (`Add`), not absolute values: an
//!   absolute `SetBalance` would bake the other in-flight groups' effects
//!   into this group's entry, destroying commutativity. Commutability is
//!   designed into the entry vocabulary, not proved after the fact;
//! - the network effect is a multiset insert, commutative by nature.
//!
//! "Entry swap" is realized as ERASURE FACTORIZATION
//! (`lemma_erase_facts`): because every pair of entries commutes at the
//! replay level, a group's entries can be factored out of the fold
//! wholesale -- `replay(log) = replay(log \ g) (+) effect(g)`. This is
//! equivalent to bubbling the group to the end of the log by adjacent
//! transpositions (the Lipton-mover picture), packaged as one induction
//! instead of a quadratic swap sequence. The serialization theorem
//! (`theorem_log_refines`) then peels one closed group per step and
//! replays the peeled log as one atomic action.
//!
//! Honest scope note: in THIS specimen every entry pair commutes
//! unconditionally (deltas on one int field + multiset inserts) and the
//! guard (`v > 0`) is state-independent, so no commutation side
//! conditions or guard-stability obligations surface. A Raft-grade
//! version adds exactly those two: conditional commutation (disjoint
//! write footprints, per-key map deltas) discharged mostly by SMT, and
//! rely-guarantee stability of guards under other groups' effects --
//! the one genuinely new piece of implementation-side reasoning.

use crate::examples::deposit_batch::spec::*;
use vstd::multiset::*;
use vstd::prelude::*;

verus! {

/// Group-tagged entries. `Add(g, d)` is a DELTA on the balance;
/// `Close(g, v)` claims group `g`'s entries as one `LDeposit(v)`.
pub enum Entry {
    Add(int, int),
    Send(int, BMsg),
    Close(int, int),
}

pub open spec fn group_of(e: Entry) -> int {
    match e {
        Entry::Add(g, _) => g,
        Entry::Send(g, _) => g,
        Entry::Close(g, _) => g,
    }
}

pub open spec fn delta(e: Entry) -> int {
    match e {
        Entry::Add(_, d) => d,
        _ => 0,
    }
}

pub open spec fn send_msg(e: Entry) -> BMsg {
    match e {
        Entry::Send(_, m) => m,
        _ => arbitrary(),
    }
}

pub open spec fn close_amount(e: Entry) -> int {
    match e {
        Entry::Close(_, v) => v,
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
        Entry::Close(_, _) => s,
    }
}

pub open spec fn replay(log: Seq<Entry>) -> BankState
    decreases log.len(),
{
    if log.len() == 0 {
        init_state()
    } else {
        apply_entry(replay(log.drop_last()), log.last())
    }
}

// ---------------------------------------------------------------
// Derived commutative-monoid quantities: the fold's image
// ---------------------------------------------------------------

pub open spec fn net_delta(log: Seq<Entry>) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        0int
    } else {
        net_delta(log.drop_last()) + delta(log.last())
    }
}

pub open spec fn sends(log: Seq<Entry>) -> Multiset<BMsg>
    decreases log.len(),
{
    if log.len() == 0 {
        Multiset::<BMsg>::empty()
    } else if log.last() is Send {
        sends(log.drop_last()).insert(send_msg(log.last()))
    } else {
        sends(log.drop_last())
    }
}

/// Replay factors through the commutative image: order of entries is
/// irrelevant to the replayed state. This is what delta entries and the
/// multiset network buy.
pub proof fn lemma_replay_factors(log: Seq<Entry>)
    ensures
        replay(log).balance == net_delta(log),
        replay(log).sent == sends(log),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_replay_factors(log.drop_last());
    }
}

// ---------------------------------------------------------------
// Segmentation by projection
// ---------------------------------------------------------------

/// Group g's segment: the subsequence of entries tagged g. Contiguity is
/// no longer required -- other groups' entries may interleave freely.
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

/// The log with group g's entries removed.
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

pub open spec fn no_close(p: Seq<Entry>) -> bool
    decreases p.len(),
{
    p.len() == 0 || (no_close(p.drop_last()) && !(p.last() is Close))
}

// ---------------------------------------------------------------
// Refinement
// ---------------------------------------------------------------

pub open spec fn group_closed(log: Seq<Entry>, g: int) -> bool {
    let p = proj(log, g);
    p.len() > 0 && p.last() is Close
}

/// Group g's projection is one atomic `LDeposit` step: exactly one Close,
/// at the end; net balance delta v; emissions exactly {Intent, Receipt}.
pub open spec fn group_refines(log: Seq<Entry>, g: int) -> bool {
    let p = proj(log, g);
    let v = close_amount(p.last());
    &&& p.len() > 0
    &&& p.last() is Close
    &&& no_close(p.drop_last())
    &&& v > 0
    &&& net_delta(p) == v
    &&& sends(p) == Multiset::<BMsg>::empty()
        .insert(BMsg::Intent { amount: v })
        .insert(BMsg::Receipt { amount: v })
}

/// Every closed group refines. Open groups are unconstrained -- that is
/// where the in-flight actions live.
pub open spec fn log_inv(log: Seq<Entry>) -> bool {
    forall|g: int| #![auto] group_closed(log, g) ==> group_refines(log, g)
}

/// Every group that appears in the log has been closed.
pub open spec fn fully_closed(log: Seq<Entry>) -> bool {
    forall|g: int| #![auto] proj(log, g).len() > 0 ==> group_closed(log, g)
}

// ---------------------------------------------------------------
// Push lemmas (definitional; what the instrumentation composes)
// ---------------------------------------------------------------

pub proof fn lemma_net_delta_push(p: Seq<Entry>, e: Entry)
    ensures
        net_delta(p.push(e)) == net_delta(p) + delta(e),
{
    assert(p.push(e).drop_last() =~= p);
}

pub proof fn lemma_sends_push(p: Seq<Entry>, e: Entry)
    ensures
        e is Send ==> sends(p.push(e)) == sends(p).insert(send_msg(e)),
        !(e is Send) ==> sends(p.push(e)) == sends(p),
{
    assert(p.push(e).drop_last() =~= p);
}

pub proof fn lemma_no_close_push(p: Seq<Entry>, e: Entry)
    ensures
        no_close(p.push(e)) == (no_close(p) && !(e is Close)),
{
    assert(p.push(e).drop_last() =~= p);
}

/// Pushing an entry extends its own group's projection and no other's.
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

// ---------------------------------------------------------------
// The lemmas the instrumented implementation calls
// ---------------------------------------------------------------

/// Appending a non-Close entry: `log_inv` survives for free (the touched
/// group is open afterwards, so it owes nothing yet), and the entry's own
/// group accumulates its effect.
pub proof fn lemma_push_non_close(log: Seq<Entry>, e: Entry)
    requires
        log_inv(log),
        !(e is Close),
    ensures
        log_inv(log.push(e)),
        replay(log.push(e)) == apply_entry(replay(log), e),
        proj(log.push(e), group_of(e)) == proj(log, group_of(e)).push(e),
        forall|g2: int| #![auto]
            g2 != group_of(e) ==> proj(log.push(e), g2) == proj(log, g2),
        net_delta(proj(log.push(e), group_of(e)))
            == net_delta(proj(log, group_of(e))) + delta(e),
        e is Send ==> sends(proj(log.push(e), group_of(e)))
            == sends(proj(log, group_of(e))).insert(send_msg(e)),
        !(e is Send) ==> sends(proj(log.push(e), group_of(e)))
            == sends(proj(log, group_of(e))),
        no_close(proj(log.push(e), group_of(e)))
            == no_close(proj(log, group_of(e))),
{
    let pushed = log.push(e);
    let g = group_of(e);
    assert(pushed.drop_last() =~= log);
    lemma_proj_push(log, e);
    lemma_net_delta_push(proj(log, g), e);
    lemma_sends_push(proj(log, g), e);
    lemma_no_close_push(proj(log, g), e);
    assert forall|g2: int| #![auto]
        group_closed(pushed, g2) implies group_refines(pushed, g2) by {
        if g2 == g {
            // The touched group now ends in a non-Close entry: not
            // closed, so it owes nothing.
            assert(proj(pushed, g2).last() == e);
            assert(false);
        } else {
            assert(proj(pushed, g2) == proj(log, g2));
            assert(group_refines(log, g2));
        }
    }
}

/// Closing a group. The caller owes exactly one thing: the group's
/// accumulated effect (net delta, emissions) is one `LDeposit(v)` step.
/// Nothing about other groups -- open or closed -- is re-proved.
pub proof fn lemma_push_close(log: Seq<Entry>, g: int, v: int)
    requires
        log_inv(log),
        no_close(proj(log, g)),
        v > 0,
        net_delta(proj(log, g)) == v,
        sends(proj(log, g)) == Multiset::<BMsg>::empty()
            .insert(BMsg::Intent { amount: v })
            .insert(BMsg::Receipt { amount: v }),
    ensures
        log_inv(log.push(Entry::Close(g, v))),
        group_closed(log.push(Entry::Close(g, v)), g),
        replay(log.push(Entry::Close(g, v))) == replay(log),
        proj(log.push(Entry::Close(g, v)), g) == proj(log, g).push(Entry::Close(g, v)),
        forall|g2: int| #![auto]
            g2 != g ==> proj(log.push(Entry::Close(g, v)), g2) == proj(log, g2),
{
    let e = Entry::Close(g, v);
    let pushed = log.push(e);
    let p = proj(log, g);
    assert(pushed.drop_last() =~= log);
    lemma_proj_push(log, e);
    lemma_net_delta_push(p, e);
    lemma_sends_push(p, e);
    let p2 = p.push(e);
    assert(p2.drop_last() =~= p);
    assert(group_refines(pushed, g));
    assert forall|g2: int| #![auto]
        group_closed(pushed, g2) implies group_refines(pushed, g2) by {
        if g2 != g {
            assert(proj(pushed, g2) == proj(log, g2));
            assert(group_refines(log, g2));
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
// Erasure factorization: the commutation argument
// ---------------------------------------------------------------

/// Factoring one group out of the fold. This is where commutativity is
/// spent: each inductive step commutes the last entry past the erased
/// group's accumulated effect (integer addition and multiset insertion
/// commute), which is exactly the adjacent-transposition argument run
/// once instead of quadratically.
pub proof fn lemma_erase_facts(log: Seq<Entry>, g: int)
    ensures
        erase_group(log, g).len() + proj(log, g).len() == log.len(),
        net_delta(log) == net_delta(erase_group(log, g)) + net_delta(proj(log, g)),
        sends(log) == sends(erase_group(log, g)).add(sends(proj(log, g))),
    decreases log.len(),
{
    if log.len() == 0 {
        assert(sends(log) =~= sends(erase_group(log, g)).add(sends(proj(log, g))));
    } else {
        let dl = log.drop_last();
        let e = log.last();
        lemma_erase_facts(dl, g);
        if group_of(e) == g {
            lemma_net_delta_push(proj(dl, g), e);
            lemma_sends_push(proj(dl, g), e);
            if e is Send {
                assert(sends(erase_group(dl, g)).add(sends(proj(dl, g)).insert(send_msg(e)))
                    =~= sends(erase_group(dl, g)).add(sends(proj(dl, g))).insert(send_msg(e)));
            }
        } else {
            lemma_net_delta_push(erase_group(dl, g), e);
            lemma_sends_push(erase_group(dl, g), e);
            if e is Send {
                assert(sends(erase_group(dl, g)).insert(send_msg(e)).add(sends(proj(dl, g)))
                    =~= sends(erase_group(dl, g)).add(sends(proj(dl, g))).insert(send_msg(e)));
            }
        }
    }
}

/// Erasing group g leaves every other group's projection untouched.
pub proof fn lemma_proj_erase(log: Seq<Entry>, g: int, g2: int)
    requires
        g2 != g,
    ensures
        proj(erase_group(log, g), g2) == proj(log, g2),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_proj_erase(log.drop_last(), g, g2);
        let e = log.last();
        if group_of(e) != g {
            lemma_proj_push(erase_group(log.drop_last(), g), e);
        }
    }
}

/// Erasing group g leaves nothing of group g.
pub proof fn lemma_proj_erase_self(log: Seq<Entry>, g: int)
    ensures
        proj(erase_group(log, g), g) == Seq::<Entry>::empty(),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_proj_erase_self(log.drop_last(), g);
        let e = log.last();
        if group_of(e) != g {
            lemma_proj_push(erase_group(log.drop_last(), g), e);
        }
    }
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
        exists|prev: BankState, v: int| #![auto]
            reachable_n(prev, (n - 1) as nat) && LDeposit(prev, s, v)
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

pub proof fn lemma_reachable_step(prev: BankState, s: BankState, v: int)
    requires
        reachable(prev),
        LDeposit(prev, s, v),
    ensures
        reachable(s),
{
    let n = choose|n: nat| reachable_n(prev, n);
    let m: nat = n + 1;
    assert(reachable_n(prev, (m - 1) as nat) && LDeposit(prev, s, v));
    assert(reachable_n(s, m));
}

// ---------------------------------------------------------------
// The serialization theorem
// ---------------------------------------------------------------

/// THE ENTRY THEOREM, interleaved edition: a log whose groups are all
/// closed and individually refining replays to a spec-reachable state,
/// REGARDLESS of how the groups' entries interleave. The proof serializes
/// the log ghost-side: peel the last entry's group wholesale (erasure
/// factorization), recurse on the strictly shorter remainder, and append
/// the peeled group as one atomic `LDeposit` step.
pub proof fn theorem_log_refines(log: Seq<Entry>)
    requires
        log_inv(log),
        fully_closed(log),
    ensures
        reachable(replay(log)),
    decreases log.len(),
{
    if log.len() == 0 {
        lemma_reachable_init();
    } else {
        let g = group_of(log.last());
        let p = proj(log, g);
        assert(p.len() > 0);
        assert(group_closed(log, g));
        assert(group_refines(log, g));
        let v = close_amount(p.last());
        let sub = erase_group(log, g);
        lemma_erase_facts(log, g);
        lemma_proj_erase_self(log, g);

        assert(log_inv(sub)) by {
            assert forall|g2: int| #![auto]
                group_closed(sub, g2) implies group_refines(sub, g2) by {
                if g2 == g {
                    assert(proj(sub, g2).len() == 0);
                    assert(false);
                } else {
                    lemma_proj_erase(log, g, g2);
                    assert(group_refines(log, g2));
                }
            }
        }
        assert(fully_closed(sub)) by {
            assert forall|g2: int| #![auto]
                proj(sub, g2).len() > 0 implies group_closed(sub, g2) by {
                if g2 == g {
                    assert(false);
                } else {
                    lemma_proj_erase(log, g, g2);
                    assert(group_closed(log, g2));
                }
            }
        }
        assert(sub.len() < log.len());
        theorem_log_refines(sub);

        lemma_replay_factors(log);
        lemma_replay_factors(sub);
        assert(replay(log).balance == replay(sub).balance + v);
        assert(replay(log).sent == replay(sub).sent
            .insert(BMsg::Intent { amount: v })
            .insert(BMsg::Receipt { amount: v })) by {
            assert(replay(sub).sent.add(
                Multiset::<BMsg>::empty()
                    .insert(BMsg::Intent { amount: v })
                    .insert(BMsg::Receipt { amount: v }))
                =~= replay(sub).sent
                    .insert(BMsg::Intent { amount: v })
                    .insert(BMsg::Receipt { amount: v }));
        }
        lemma_reachable_step(replay(sub), replay(log), v);
    }
}

} // verus!
