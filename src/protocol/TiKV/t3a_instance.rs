//! [T3a] A positive witness for the async-commit extension: one concrete behaviour through the new
//! actions, so that none of them is vacuous. Transaction 1 (primary 10, secondary 11) prewrites both keys
//! asynchronously with minimum 3 after a read at 2 on key 11, is decided at 3 with no TSO ticket, is
//! observed, installs both keys through `ResolveCommit` (the primary too), and a read at 4 sees it.
//! Transaction 6 (primary 11, secondary 10) prewrites its primary asynchronously; an observer finds 10
//! unlocked and fences it; the primary is then rolled back (allowed because of the fence) and 10 resolved.
//! `theorem_t3a_witness`: the sequence is a behaviour of the spec; `theorem_safety` then holds at every state.
use vstd::prelude::*;
use super::model::*;
use super::safety::*;

verus! {

pub open spec fn intent2(primary: int, other: int, floor: int) -> Intent {
    Intent { primary, keys: Set::empty().insert(primary).insert(other),
        data_keys: Set::empty().insert(primary).insert(other), initial_floor: floor, deletes: Set::empty(), lockable: Set::empty().insert(primary).insert(other) }
}

pub open spec fn c3() -> Config {
    Map::empty().insert(1int, intent2(10, 11, 2)).insert(6int, intent2(11, 10, 7))
}

pub proof fn lemma_c3_ok()
    ensures config_ok(c3()),
{
    let c = c3();
    assert forall|t: int| #![auto] c.dom().contains(t) implies t > 0 && c[t].keys.contains(c[t].primary)
        && c[t].data_keys.subset_of(c[t].keys) && c[t].initial_floor > t by {
        assert(t == 1 || t == 6);
    }
}

pub open spec fn a0() -> Action { Action::Begin { txn: 1 } }
pub open spec fn a1() -> Action { Action::Snapshot { ts: 2 } }
pub open spec fn a2() -> Action { Action::ReadKey { read: Read { ts: 2, key: 11, writer: 0 } } }
pub open spec fn a3() -> Action { Action::PrewriteAsync { txn: 1, key: 10, min: 3 } }
pub open spec fn a4() -> Action { Action::PrewriteAsync { txn: 1, key: 11, min: 3 } }
pub open spec fn a5() -> Action { Action::DecideAsync { txn: 1, ts: 3 } }
pub open spec fn a6() -> Action { Action::ObserveStatus { txn: 1 } }
pub open spec fn a7() -> Action { Action::ResolveCommit { txn: 1, key: 10 } }
pub open spec fn a8() -> Action { Action::ResolveCommit { txn: 1, key: 11 } }
pub open spec fn a9() -> Action { Action::Snapshot { ts: 4 } }
pub open spec fn a10() -> Action { Action::ReadKey { read: Read { ts: 4, key: 11, writer: 1 } } }
pub open spec fn a11() -> Action { Action::Begin { txn: 6 } }
pub open spec fn a12() -> Action { Action::PrewriteAsync { txn: 6, key: 11, min: 7 } }
pub open spec fn a13() -> Action { Action::FenceSecondary { txn: 6, key: 10 } }
pub open spec fn a14() -> Action { Action::AbortPrimary { txn: 6 } }
pub open spec fn a15() -> Action { Action::ResolveAbort { txn: 6, key: 10 } }

pub open spec fn s0() -> State { initial() }
pub open spec fn s1() -> State { apply(c3(), s0(), a0()) }
pub open spec fn s2() -> State { apply(c3(), s1(), a1()) }
pub open spec fn s3() -> State { apply(c3(), s2(), a2()) }
pub open spec fn s4() -> State { apply(c3(), s3(), a3()) }
pub open spec fn s5() -> State { apply(c3(), s4(), a4()) }
pub open spec fn s6() -> State { apply(c3(), s5(), a5()) }
pub open spec fn s7() -> State { apply(c3(), s6(), a6()) }
pub open spec fn s8() -> State { apply(c3(), s7(), a7()) }
pub open spec fn s9() -> State { apply(c3(), s8(), a8()) }
pub open spec fn s10() -> State { apply(c3(), s9(), a9()) }
pub open spec fn s11() -> State { apply(c3(), s10(), a10()) }
pub open spec fn s12() -> State { apply(c3(), s11(), a11()) }
pub open spec fn s13() -> State { apply(c3(), s12(), a12()) }
pub open spec fn s14() -> State { apply(c3(), s13(), a13()) }
pub open spec fn s15() -> State { apply(c3(), s14(), a14()) }
pub open spec fn s16() -> State { apply(c3(), s15(), a15()) }

pub proof fn en0()
    ensures enabled(c3(), s0(), a0()),
{

}

pub proof fn en1()
    ensures enabled(c3(), s1(), a1()),
{

}

pub proof fn en2()
    ensures enabled(c3(), s2(), a2()),
{

}

pub proof fn en3()
    ensures enabled(c3(), s3(), a3()),
{
    assert(s3().reads =~= Set::empty().insert(Read { ts: 2, key: 11, writer: 0 }));
}

pub proof fn en4()
    ensures enabled(c3(), s4(), a4()),
{
    assert forall|r: Read| #[trigger] s4().reads.contains(r) && r.key == 11 implies 3 > r.ts by { assert(r == Read { ts: 2, key: 11, writer: 0 }); }
}

pub proof fn en5()
    ensures enabled(c3(), s5(), a5()),
{
    assert(s5().lower[1] == 3);
    assert forall|k: int| #![auto] c3()[1].keys.contains(k) implies owns(s5(), 1, k) && s5().mins.dom().contains(k) && s5().mins[k] <= 3 by { assert(k == 10 || k == 11); }
    assert(c3()[1].keys.contains(10) && s5().mins[10] == 3);
}

pub proof fn en6()
    ensures enabled(c3(), s6(), a6()),
{

}

pub proof fn en7()
    ensures enabled(c3(), s7(), a7()),
{

}

pub proof fn en8()
    ensures enabled(c3(), s8(), a8()),
{

}

pub proof fn en9()
    ensures enabled(c3(), s9(), a9()),
{

}

pub proof fn en10()
    ensures enabled(c3(), s10(), a10()),
{
    assert(s10().installed.contains((1, 11)) && s10().commits[1] == 3);
    assert forall|t: int| #![auto] s10().installed.contains((t, 11)) implies t == 1 by {}
}

pub proof fn en11()
    ensures enabled(c3(), s11(), a11()),
{

}

pub proof fn en12()
    ensures enabled(c3(), s12(), a12()),
{
    assert forall|u: int| #![auto] s12().installed.contains((u, 11)) implies s12().commits[u] <= 6 by { assert(u == 1); }
    assert forall|r: Read| #[trigger] s12().reads.contains(r) && r.key == 11 implies 7 > r.ts by { assert(r == Read { ts: 2, key: 11, writer: 0 } || r == Read { ts: 4, key: 11, writer: 1 }); }
}

pub proof fn en13()
    ensures enabled(c3(), s13(), a13()),
{
    assert(!s13().locks.dom().contains(10));
}

pub proof fn en14()
    ensures enabled(c3(), s14(), a14()),
{
    assert(s14().fence.contains((6, 10)));
    assert(fenced(c3(), s14(), 6));
}

pub proof fn en15()
    ensures enabled(c3(), s15(), a15()),
{
    assert(s15().fence.contains((6, 10)));
    assert(fenced(c3(), s15(), 6));
}

pub open spec fn st(i: int) -> State { if i == 0 { s0() } else if i == 1 { s1() } else if i == 2 { s2() } else if i == 3 { s3() } else if i == 4 { s4() } else if i == 5 { s5() } else if i == 6 { s6() } else if i == 7 { s7() } else if i == 8 { s8() } else if i == 9 { s9() } else if i == 10 { s10() } else if i == 11 { s11() } else if i == 12 { s12() } else if i == 13 { s13() } else if i == 14 { s14() } else if i == 15 { s15() } else { s16() } }
pub open spec fn act(i: int) -> Action { if i == 0 { a0() } else if i == 1 { a1() } else if i == 2 { a2() } else if i == 3 { a3() } else if i == 4 { a4() } else if i == 5 { a5() } else if i == 6 { a6() } else if i == 7 { a7() } else if i == 8 { a8() } else if i == 9 { a9() } else if i == 10 { a10() } else if i == 11 { a11() } else if i == 12 { a12() } else if i == 13 { a13() } else if i == 14 { a14() } else { a15() } }
pub open spec fn states() -> Seq<State> { Seq::new(17, |i: int| st(i)) }
pub open spec fn actions() -> Seq<Action> { Seq::new(16, |i: int| act(i)) }

/// The witness is a behaviour of the spec: transaction 1 committed at 3 with both keys installed, 6 aborted.
pub proof fn theorem_t3a_witness()
    ensures
        config_ok(c3()),
        behavior(c3(), states(), actions()),
        states()[16].commits[1] == 3 && states()[16].async_decided.contains(1)
            && states()[16].installed.contains((1, 10)) && states()[16].installed.contains((1, 11)),
        states()[16].aborted.contains(6) && states()[16].fence.contains((6, 10)),
        forall|i: int| #![trigger states()[i]] 0 <= i < states().len() ==> inv(c3(), states()[i]),
{
    lemma_c3_ok();
    assert forall|i: int| 0 <= i < actions().len() implies step(c3(), states()[i], states()[i + 1], actions()[i]) by {
        if i == 0 { en0(); } else if i == 1 { en1(); } else if i == 2 { en2(); } else if i == 3 { en3(); } else if i == 4 { en4(); } else if i == 5 { en5(); } else if i == 6 { en6(); } else if i == 7 { en7(); } else if i == 8 { en8(); } else if i == 9 { en9(); } else if i == 10 { en10(); } else if i == 11 { en11(); } else if i == 12 { en12(); } else if i == 13 { en13(); } else if i == 14 { en14(); } else if i == 15 { en15(); }
    }
    assert(states()[16] == s16());
    assert forall|i: int| #![trigger states()[i]] 0 <= i < states().len() implies inv(c3(), states()[i]) by {
        theorem_safety(c3(), states(), actions(), i);
    }
}

} // verus!
