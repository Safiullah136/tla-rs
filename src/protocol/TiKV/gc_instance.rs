//! [GC-2] A positive witness for the garbage-collection extension: one concrete behaviour through the new
//! actions, so that none of them is vacuous. Transaction 1 (primary 10, a neutral key 12) commits at 2 through a
//! TSO ticket and installs both records; transaction 4 deletes 10 and commits at 5; transaction 8 (primary 11,
//! secondary 10) prewrites its primary asynchronously, an observer fences 10, and the primary is rolled back. With
//! no lock standing, the safe point advances to 9; then 1's version of 10 is collected (shadowed by 4's `Delete`),
//! 1's neutral record of 12 is collected, 4's `Delete` is collected as the last version at or below the safe point,
//! 8's fence is collected, and 8's rollback record is collapsed. A read at 12 then sees no value on 10
//! (`writer: 0`: the collected `Delete` is the newest visible version). `theorem_gc_witness`: the sequence is a
//! behaviour of the spec; `theorem_safety` then holds at every state, the decisions (`commits`) intact.
use vstd::prelude::*;
use super::model::*;
use super::safety::*;

verus! {

pub open spec fn c4() -> Config {
    Map::empty()
        .insert(1int, Intent { primary: 10, keys: Set::empty().insert(10).insert(12), data_keys: Set::empty().insert(10), initial_floor: 2, deletes: Set::empty(), lockable: Set::empty().insert(10).insert(12) })
        .insert(4int, Intent { primary: 10, keys: Set::empty().insert(10), data_keys: Set::empty().insert(10), initial_floor: 5, deletes: Set::empty().insert(10), lockable: Set::empty().insert(10) })
        .insert(8int, Intent { primary: 11, keys: Set::empty().insert(11).insert(10), data_keys: Set::empty().insert(11).insert(10), initial_floor: 9, deletes: Set::empty(), lockable: Set::empty().insert(11).insert(10) })
}

pub proof fn lemma_c4_ok()
    ensures config_ok(c4()),
{
    let c = c4();
    assert forall|t: int| #![auto] c.dom().contains(t) implies t > 0 && c[t].keys.contains(c[t].primary)
        && c[t].data_keys.subset_of(c[t].keys) && c[t].initial_floor > t && c[t].deletes.subset_of(c[t].data_keys) by {
        assert(t == 1 || t == 4 || t == 8);
    }
}

pub open spec fn a0() -> Action { Action::Begin { txn: 1 } }
pub open spec fn a1() -> Action { Action::Prewrite { txn: 1, key: 10 } }
pub open spec fn a2() -> Action { Action::Prewrite { txn: 1, key: 12 } }
pub open spec fn a3() -> Action { Action::IssueCommit { txn: 1, ts: 2 } }
pub open spec fn a4() -> Action { Action::CommitPrimary { txn: 1 } }
pub open spec fn a5() -> Action { Action::ObserveStatus { txn: 1 } }
pub open spec fn a6() -> Action { Action::ResolveCommit { txn: 1, key: 12 } }
pub open spec fn a7() -> Action { Action::Begin { txn: 4 } }
pub open spec fn a8() -> Action { Action::Prewrite { txn: 4, key: 10 } }
pub open spec fn a9() -> Action { Action::IssueCommit { txn: 4, ts: 5 } }
pub open spec fn a10() -> Action { Action::CommitPrimary { txn: 4 } }
pub open spec fn a11() -> Action { Action::Begin { txn: 8 } }
pub open spec fn a12() -> Action { Action::PrewriteAsync { txn: 8, key: 11, min: 9 } }
pub open spec fn a13() -> Action { Action::FenceSecondary { txn: 8, key: 10 } }
pub open spec fn a14() -> Action { Action::AbortPrimary { txn: 8 } }
pub open spec fn a15() -> Action { Action::AdvanceSafePoint { sp: 9 } }
pub open spec fn a16() -> Action { Action::GcVersion { txn: 1, key: 10 } }
pub open spec fn a17() -> Action { Action::GcNeutral { txn: 1, key: 12 } }
pub open spec fn a18() -> Action { Action::GcDelete { txn: 4, key: 10 } }
pub open spec fn a19() -> Action { Action::GcFence { txn: 8, key: 10 } }
pub open spec fn a20() -> Action { Action::Collapse { txn: 8, key: 11 } }
pub open spec fn a21() -> Action { Action::Snapshot { ts: 12 } }
pub open spec fn a22() -> Action { Action::ReadKey { read: Read { ts: 12, key: 10, writer: 0 } } }

pub open spec fn s0() -> State { initial() }
pub open spec fn s1() -> State { apply(c4(), s0(), a0()) }
pub open spec fn s2() -> State { apply(c4(), s1(), a1()) }
pub open spec fn s3() -> State { apply(c4(), s2(), a2()) }
pub open spec fn s4() -> State { apply(c4(), s3(), a3()) }
pub open spec fn s5() -> State { apply(c4(), s4(), a4()) }
pub open spec fn s6() -> State { apply(c4(), s5(), a5()) }
pub open spec fn s7() -> State { apply(c4(), s6(), a6()) }
pub open spec fn s8() -> State { apply(c4(), s7(), a7()) }
pub open spec fn s9() -> State { apply(c4(), s8(), a8()) }
pub open spec fn s10() -> State { apply(c4(), s9(), a9()) }
pub open spec fn s11() -> State { apply(c4(), s10(), a10()) }
pub open spec fn s12() -> State { apply(c4(), s11(), a11()) }
pub open spec fn s13() -> State { apply(c4(), s12(), a12()) }
pub open spec fn s14() -> State { apply(c4(), s13(), a13()) }
pub open spec fn s15() -> State { apply(c4(), s14(), a14()) }
pub open spec fn s16() -> State { apply(c4(), s15(), a15()) }
pub open spec fn s17() -> State { apply(c4(), s16(), a16()) }
pub open spec fn s18() -> State { apply(c4(), s17(), a17()) }
pub open spec fn s19() -> State { apply(c4(), s18(), a18()) }
pub open spec fn s20() -> State { apply(c4(), s19(), a19()) }
pub open spec fn s21() -> State { apply(c4(), s20(), a20()) }
pub open spec fn s22() -> State { apply(c4(), s21(), a21()) }
pub open spec fn s23() -> State { apply(c4(), s22(), a22()) }

pub proof fn en0() ensures enabled(c4(), s0(), a0()) {}
pub proof fn en1() ensures enabled(c4(), s1(), a1()) {}
pub proof fn en2() ensures enabled(c4(), s2(), a2()) {}
pub proof fn en3()
    ensures enabled(c4(), s3(), a3()),
{
    assert forall|k: int| #![auto] c4()[1].keys.contains(k) implies owns(s3(), 1, k) by { assert(k == 10 || k == 12); }
    assert(c4()[1].keys.contains(12) && !s3().mins.dom().contains(12));
}
pub proof fn en4() ensures enabled(c4(), s4(), a4()) {}
pub proof fn en5() ensures enabled(c4(), s5(), a5()) {}
pub proof fn en6() ensures enabled(c4(), s6(), a6()) {}
pub proof fn en7() ensures enabled(c4(), s7(), a7()) {}
pub proof fn en8()
    ensures enabled(c4(), s8(), a8()),
{
    assert forall|u: int| #![auto] s8().installed.contains((u, 10)) implies s8().commits[u] <= 4 by { assert(u == 1); }
}
pub proof fn en9()
    ensures enabled(c4(), s9(), a9()),
{
    assert forall|k: int| #![auto] c4()[4].keys.contains(k) implies owns(s9(), 4, k) by { assert(k == 10); }
    assert(c4()[4].keys.contains(10) && !s9().mins.dom().contains(10));
}
pub proof fn en10() ensures enabled(c4(), s10(), a10()) {}
pub proof fn en11() ensures enabled(c4(), s11(), a11()) {}
pub proof fn en12()
    ensures enabled(c4(), s12(), a12()),
{
    assert forall|u: int| #![auto] s12().installed.contains((u, 11)) implies s12().commits[u] <= 8 by { assert(false); }
    assert forall|r: Read| #[trigger] s12().reads.contains(r) && r.key == 11 implies 9 > r.ts by { assert(false); }
}
pub proof fn en13()
    ensures enabled(c4(), s13(), a13()),
{
    assert(!s13().locks.dom().contains(10));
}
pub proof fn en14()
    ensures enabled(c4(), s14(), a14()),
{
    assert(s14().fence.contains((8, 10)));
    assert(fenced(c4(), s14(), 8));
}
pub proof fn en15()
    ensures enabled(c4(), s15(), a15()),
{
    assert(s15().locks =~= Map::empty());
}
pub proof fn en16()
    ensures enabled(c4(), s16(), a16()),
{
    assert(s16().installed.contains((4, 10)) && c4()[4].data_keys.contains(10) && s16().commits[1] < s16().commits[4] && s16().commits[4] <= 9);
}
pub proof fn en17() ensures enabled(c4(), s17(), a17()) {}
pub proof fn en18()
    ensures enabled(c4(), s18(), a18()),
{
    assert forall|u: int| #[trigger] s18().installed.contains((u, 10)) && c4()[u].data_keys.contains(10) && u != 4 implies s18().commits[u] > 9 by {
        assert(u == 1 || u == 4);
    }
}
pub proof fn en19() ensures enabled(c4(), s19(), a19()) {}
pub proof fn en20() ensures enabled(c4(), s20(), a20()) {}
pub proof fn en21() ensures enabled(c4(), s21(), a21()) {}
pub proof fn en22()
    ensures enabled(c4(), s22(), a22()),
{
    assert(!s22().locks.dom().contains(10));
    assert forall|t: int| #![auto] s22().installed.contains((t, 10)) implies false by {}
}

pub open spec fn st(i: int) -> State {
    if i == 0 { s0() } else if i == 1 { s1() } else if i == 2 { s2() } else if i == 3 { s3() } else if i == 4 { s4() }
    else if i == 5 { s5() } else if i == 6 { s6() } else if i == 7 { s7() } else if i == 8 { s8() } else if i == 9 { s9() }
    else if i == 10 { s10() } else if i == 11 { s11() } else if i == 12 { s12() } else if i == 13 { s13() } else if i == 14 { s14() }
    else if i == 15 { s15() } else if i == 16 { s16() } else if i == 17 { s17() } else if i == 18 { s18() } else if i == 19 { s19() }
    else if i == 20 { s20() } else if i == 21 { s21() } else if i == 22 { s22() } else { s23() }
}
pub open spec fn act(i: int) -> Action {
    if i == 0 { a0() } else if i == 1 { a1() } else if i == 2 { a2() } else if i == 3 { a3() } else if i == 4 { a4() }
    else if i == 5 { a5() } else if i == 6 { a6() } else if i == 7 { a7() } else if i == 8 { a8() } else if i == 9 { a9() }
    else if i == 10 { a10() } else if i == 11 { a11() } else if i == 12 { a12() } else if i == 13 { a13() } else if i == 14 { a14() }
    else if i == 15 { a15() } else if i == 16 { a16() } else if i == 17 { a17() } else if i == 18 { a18() } else if i == 19 { a19() }
    else if i == 20 { a20() } else if i == 21 { a21() } else { a22() }
}
pub open spec fn states() -> Seq<State> { Seq::new(24, |i: int| st(i)) }
pub open spec fn actions() -> Seq<Action> { Seq::new(23, |i: int| act(i)) }

/// The witness is a behaviour of the spec: the records of 1 and 4 and the fence of 8 collected, the decisions
/// intact, a read at 12 seeing no value on 10.
pub proof fn theorem_gc_witness()
    ensures
        config_ok(c4()),
        behavior(c4(), states(), actions()),
        states()[23].safe_point == 9,
        states()[23].commits[1] == 2 && states()[23].commits[4] == 5 && states()[23].aborted.contains(8),
        !states()[23].installed.contains((1, 10)) && !states()[23].installed.contains((1, 12)) && !states()[23].installed.contains((4, 10)),
        !states()[23].fence.contains((8, 10)) && !states()[23].rollback.contains((8, 11)),
        states()[23].reads.contains(Read { ts: 12, key: 10, writer: 0 }),
        forall|i: int| #![trigger states()[i]] 0 <= i < states().len() ==> inv(c4(), states()[i]),
{
    lemma_c4_ok();
    assert forall|i: int| 0 <= i < actions().len() implies step(c4(), states()[i], states()[i + 1], actions()[i]) by {
        if i == 0 { en0(); } else if i == 1 { en1(); } else if i == 2 { en2(); } else if i == 3 { en3(); } else if i == 4 { en4(); }
        else if i == 5 { en5(); } else if i == 6 { en6(); } else if i == 7 { en7(); } else if i == 8 { en8(); } else if i == 9 { en9(); }
        else if i == 10 { en10(); } else if i == 11 { en11(); } else if i == 12 { en12(); } else if i == 13 { en13(); } else if i == 14 { en14(); }
        else if i == 15 { en15(); } else if i == 16 { en16(); } else if i == 17 { en17(); } else if i == 18 { en18(); } else if i == 19 { en19(); }
        else if i == 20 { en20(); } else if i == 21 { en21(); } else { en22(); }
    }
    assert(states()[23] == s23());
    assert forall|i: int| #![trigger states()[i]] 0 <= i < states().len() implies inv(c4(), states()[i]) by {
        theorem_safety(c4(), states(), actions(), i);
    }
}

} // verus!
