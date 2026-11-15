//! The ghost-log proof: AfekSimplified refines LinearSnapshot, with one history (the log) and no other
//! auxiliary variable.
//!
//! - Instrumentation (`entries`): every step of A appends what it did, in the spec's vocabulary, plus the reads
//!   it made (`R1`, `R2`), the retries (`RT`) and one mark, `M1(i)`, where reader i's first scan completes.
//! - Replay (`replay`): the spec state the log reaches, minus the readers' `istate`.
//! - Explanation (`explain`): the LinearSnapshot execution the log stands for. Every entry maps to its spec step,
//!   except a mark: `M1(i)` maps to `DoRd(i)` when the read ends after it (`will_end`), and to nothing
//!   otherwise. The decision is made when the read ends, and it places the read in the past, at its mark. This is
//!   rule R7 of `docs/ghost-log/theory/log-abstraction.md` §8.11 (retroactive commit).
//! - The theorem: every execution of A has an explanation that is a valid LinearSnapshot execution with the same
//!   visible events.
use vstd::prelude::*;
use crate::model::*;

verus! {

// ------------------------------------------------------------------------------------------------
// The log
// ------------------------------------------------------------------------------------------------

pub enum LE {
    BW(nat, int),
    DW(nat),
    EW(nat),
    BR(nat),
    R1(nat, nat),
    M1(nat),
    R2(nat, nat),
    RT(nat),
    ER(nat, Mem),
}

/// The instrumentation: what each step of A appends to the log.
pub open spec fn entries(c: Cfg, s: AS, l: AL) -> Seq<LE> {
    match l {
        AL::BeginWr(j, v) => seq![LE::BW(j, v)],
        AL::DoWr(j) => seq![LE::DW(j)],
        AL::EndWr(j) => seq![LE::EW(j)],
        AL::BeginRd(i) => seq![LE::BR(i)],
        AL::Rd1(i, j) => if full(c, a_apply(c, s, l).rd1[i as int]) {
            seq![LE::R1(i, j), LE::M1(i)]
        } else {
            seq![LE::R1(i, j)]
        },
        AL::Rd2(i, j) => seq![LE::R2(i, j)],
        AL::EndRd(i, m) => seq![LE::ER(i, m)],
        AL::Retry(i) => seq![LE::RT(i)],
    }
}

pub open spec fn log_of(c: Cfg, als: Seq<AL>) -> Seq<LE>
    decreases als.len(),
{
    if als.len() == 0 {
        Seq::empty()
    } else {
        log_of(c, als.drop_last()) + entries(c, a_run(c, als.drop_last()), als.last())
    }
}

// ------------------------------------------------------------------------------------------------
// Replay
// ------------------------------------------------------------------------------------------------

/// The spec state without the readers' istate.
pub struct PS {
    pub mem: Mem,
    pub rif: Seq<RIf>,
    pub wif: Seq<WIf>,
    pub wst: Seq<WSt>,
}

pub open spec fn proj(s: LS) -> PS {
    PS { mem: s.mem, rif: s.rif, wif: s.wif, wst: s.wst }
}

pub open spec fn pr_apply(p: PS, e: LE) -> PS {
    match e {
        LE::BW(j, v) => PS {
            wif: p.wif.update(j as int, WIf::Writing(v)),
            wst: p.wst.update(j as int, WSt::Cmd(v)),
            ..p
        },
        LE::DW(j) => PS {
            mem: p.mem.update(j as int, p.wst[j as int]->Cmd_0),
            wst: p.wst.update(j as int, WSt::Out),
            ..p
        },
        LE::EW(j) => PS { wif: p.wif.update(j as int, WIf::Idle), ..p },
        LE::BR(i) => PS { rif: p.rif.update(i as int, RIf::Reading), ..p },
        LE::ER(i, m) => PS { rif: p.rif.update(i as int, RIf::Idle(m)), ..p },
        _ => p,
    }
}

pub open spec fn replay(c: Cfg, log: Seq<LE>) -> PS
    decreases log.len(),
{
    if log.len() == 0 { proj(l_init(c)) } else { pr_apply(replay(c, log.drop_last()), log.last()) }
}

/// How many times register j has been written.
pub open spec fn cnt(log: Seq<LE>, j: nat) -> nat
    decreases log.len(),
{
    if log.len() == 0 {
        0
    } else {
        cnt(log.drop_last(), j) + (if log.last() == LE::DW(j) { 1nat } else { 0nat })
    }
}

/// Register j as A stores it (value, write count), just before log position x.
pub open spec fn snap(c: Cfg, log: Seq<LE>, x: int, j: nat) -> Pair {
    (replay(c, log.take(x)).mem[j as int], cnt(log.take(x), j))
}

/// The position of the last occurrence of `e` (-1 if none).
pub open spec fn last_of(log: Seq<LE>, e: LE) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        -1
    } else if log.last() == e {
        log.len() - 1
    } else {
        last_of(log.drop_last(), e)
    }
}

pub open spec fn log_ev(e: LE) -> Seq<Ev> {
    match e {
        LE::BW(j, v) => seq![Ev::BeginWr(j, v)],
        LE::EW(j) => seq![Ev::EndWr(j)],
        LE::BR(i) => seq![Ev::BeginRd(i)],
        LE::ER(i, m) => seq![Ev::EndRd(i, m)],
        _ => Seq::empty(),
    }
}

pub open spec fn log_trace(log: Seq<LE>) -> Seq<Ev>
    decreases log.len(),
{
    if log.len() == 0 { Seq::empty() } else { log_trace(log.drop_last()) + log_ev(log.last()) }
}

// ------------------------------------------------------------------------------------------------
// The explanation
// ------------------------------------------------------------------------------------------------

pub open spec fn is_end(e: LE, i: nat) -> bool {
    e is ER && e->ER_0 == i
}

/// After position k, reader i's next mark-or-end is an end: the read whose first scan completed at k returned.
pub open spec fn will_end(log: Seq<LE>, k: int, i: nat) -> bool
    decreases log.len() - k,
{
    if k < 0 || k + 1 >= log.len() {
        false
    } else if log[k + 1] == LE::M1(i) {
        false
    } else if is_end(log[k + 1], i) {
        true
    } else {
        will_end(log, k + 1, i)
    }
}

/// The spec step a log position stands for.
pub open spec fn ex_label(log: Seq<LE>, k: int) -> Option<LL> {
    match log[k] {
        LE::BW(j, v) => Some(LL::BeginWr(j, v)),
        LE::DW(j) => Some(LL::DoWr(j)),
        LE::EW(j) => Some(LL::EndWr(j)),
        LE::BR(i) => Some(LL::BeginRd(i)),
        LE::M1(i) => if will_end(log, k, i) { Some(LL::DoRd(i)) } else { None },
        LE::ER(i, m) => Some(LL::EndRd(i, m)),
        _ => None,
    }
}

pub open spec fn opt_push(s: Seq<LL>, o: Option<LL>) -> Seq<LL> {
    match o {
        Some(l) => s.push(l),
        None => s,
    }
}

pub open spec fn ex_range(log: Seq<LE>, a: int, b: int) -> Seq<LL>
    decreases b - a,
{
    if b <= a { Seq::empty() } else { opt_push(ex_range(log, a, b - 1), ex_label(log, b - 1)) }
}

pub open spec fn explain(log: Seq<LE>) -> Seq<LL> {
    ex_range(log, 0, log.len() as int)
}

pub open spec fn mentions(l: LL, i: nat) -> bool {
    match l {
        LL::BeginRd(r) => r == i,
        LL::DoRd(r) => r == i,
        LL::EndRd(r, m) => r == i,
        _ => false,
    }
}

pub open spec fn reader_entry(e: LE, i: nat) -> bool {
    e == LE::BR(i) || e == LE::M1(i) || is_end(e, i)
}

/// No entry of reader i's own spec steps after position k.
pub open spec fn quiet(log: Seq<LE>, k: int, i: nat) -> bool {
    forall|x: int| k < x < log.len() ==> !reader_entry(#[trigger] log[x], i)
}

// ------------------------------------------------------------------------------------------------
// The invariant
// ------------------------------------------------------------------------------------------------

pub open spec fn a_wf(c: Cfg, s: AS) -> bool {
    &&& c.nw > 0
    &&& s.imem.len() == c.nw
    &&& s.wrnum.len() == c.nw
    &&& s.wif.len() == c.nw
    &&& s.rif.len() == c.nr
    &&& s.rd1.len() == c.nr
    &&& s.rd2.len() == c.nr
    &&& forall|i: int| 0 <= i < c.nr ==> (#[trigger] s.rd1[i]).len() == c.nw
    &&& forall|i: int| 0 <= i < c.nr ==> (#[trigger] s.rd2[i]).len() == c.nw
}

pub open spec fn p_wf(c: Cfg, p: PS) -> bool {
    &&& p.mem.len() == c.nw
    &&& p.wif.len() == c.nw
    &&& p.wst.len() == c.nw
    &&& p.rif.len() == c.nr
}

pub open spec fn writer_ok(c: Cfg, s: AS, p: PS, log: Seq<LE>, j: int) -> bool {
    &&& p.wif[j] == s.wif[j]
    &&& s.imem[j] == (p.mem[j], cnt(log, j as nat))
    &&& s.wif[j] is Idle ==> s.wrnum[j] == s.imem[j].1
    &&& s.wif[j] is Writing ==> (s.wrnum[j] == s.imem[j].1 + 1 || s.wrnum[j] == s.imem[j].1)
    &&& p.wst[j] == (if s.wif[j] is Writing && s.wrnum[j] != s.imem[j].1 {
        WSt::Cmd(s.wif[j]->Writing_0)
    } else {
        WSt::Out
    })
}

pub open spec fn r1_ok(c: Cfg, s: AS, log: Seq<LE>, i: int, j: int) -> bool {
    s.rd1[i][j] is Some ==> {
        let x = last_of(log, LE::R1(i as nat, j as nat));
        &&& 0 <= x < log.len()
        &&& s.rd1[i][j] == Some(snap(c, log, x, j as nat))
        &&& full(c, s.rd1[i]) ==> x < last_of(log, LE::M1(i as nat))
    }
}

pub open spec fn r2_ok(c: Cfg, s: AS, log: Seq<LE>, i: int, j: int) -> bool {
    s.rd2[i][j] is Some ==> {
        let y = last_of(log, LE::R2(i as nat, j as nat));
        &&& full(c, s.rd1[i])
        &&& last_of(log, LE::M1(i as nat)) < y < log.len()
        &&& s.rd2[i][j] == Some(snap(c, log, y, j as nat))
    }
}

pub open spec fn reader_ok(c: Cfg, s: AS, p: PS, rst: Seq<RSt>, log: Seq<LE>, i: int) -> bool {
    &&& p.rif[i] == s.rif[i]
    &&& rst[i] == (match s.rif[i] {
        RIf::Idle(m) => RSt::Out(m),
        RIf::Reading => RSt::Cmd,
    })
    &&& s.rif[i] is Idle ==> s.rd1[i] == empty_scan(c) && s.rd2[i] == empty_scan(c)
    &&& s.rif[i] is Reading ==> {
        &&& forall|j: int| 0 <= j < c.nw ==> #[trigger] r1_ok(c, s, log, i, j)
        &&& forall|j: int| 0 <= j < c.nw ==> #[trigger] r2_ok(c, s, log, i, j)
        &&& full(c, s.rd1[i]) ==> 0 <= last_of(log, LE::M1(i as nat)) && quiet(
            log,
            last_of(log, LE::M1(i as nat)),
            i as nat,
        )
    }
}

pub open spec fn inv(c: Cfg, s: AS, log: Seq<LE>) -> bool {
    let ex = explain(log);
    let p = replay(c, log);
    let ls = l_run(c, ex);
    &&& a_wf(c, s)
    &&& p_wf(c, p)
    &&& ls.rst.len() == c.nr
    &&& l_valid(c, ex)
    &&& forall|j: int| 0 <= j < c.nw ==> #[trigger] writer_ok(c, s, p, log, j)
    &&& forall|i: int| 0 <= i < c.nr ==> #[trigger] reader_ok(c, s, p, ls.rst, log, i)
}

// ------------------------------------------------------------------------------------------------
// Lemmas about sequences, replay and counts
// ------------------------------------------------------------------------------------------------

pub proof fn lemma_take_push(log: Seq<LE>, e: LE, x: int)
    requires
        0 <= x <= log.len(),
    ensures
        log.push(e).take(x) == log.take(x),
{
    assert(log.push(e).take(x) =~= log.take(x));
}

pub proof fn lemma_take_step(log: Seq<LE>, b: int)
    requires
        0 < b <= log.len(),
    ensures
        log.take(b) == log.take(b - 1).push(log[b - 1]),
        log.take(b).drop_last() == log.take(b - 1),
        log.take(b).last() == log[b - 1],
{
    assert(log.take(b) =~= log.take(b - 1).push(log[b - 1]));
    assert(log.take(b).drop_last() =~= log.take(b - 1));
}

pub proof fn lemma_replay_push(c: Cfg, log: Seq<LE>, e: LE)
    ensures
        replay(c, log.push(e)) == pr_apply(replay(c, log), e),
        cnt(log.push(e), 0) == cnt(log, 0) + (if e == LE::DW(0) { 1nat } else { 0nat }),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_cnt_push(log: Seq<LE>, e: LE, j: nat)
    ensures
        cnt(log.push(e), j) == cnt(log, j) + (if e == LE::DW(j) { 1nat } else { 0nat }),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_last_of_push(log: Seq<LE>, e: LE, f: LE)
    ensures
        last_of(log.push(e), f) == (if e == f { log.len() as int } else { last_of(log, f) }),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_last_of_bounds(log: Seq<LE>, f: LE)
    ensures
        -1 <= last_of(log, f) < log.len(),
        last_of(log, f) >= 0 ==> log[last_of(log, f)] == f,
        forall|x: int| last_of(log, f) < x < log.len() ==> log[x] != f,
    decreases log.len(),
{
    if log.len() > 0 {
        let d = log.drop_last();
        lemma_last_of_bounds(d, f);
        if log.last() != f {
            assert forall|x: int| last_of(log, f) < x < log.len() implies log[x] != f by {
                if x < log.len() - 1 {
                    assert(log[x] == d[x]);
                }
            }
            if last_of(d, f) >= 0 {
                assert(log[last_of(d, f)] == d[last_of(d, f)]);
            }
        }
    }
}

pub proof fn lemma_log_trace_push(log: Seq<LE>, e: LE)
    ensures
        log_trace(log.push(e)) == log_trace(log) + log_ev(e),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_replay_wf(c: Cfg, log: Seq<LE>)
    ensures
        p_wf(c, replay(c, log)),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_replay_wf(c, log.drop_last());
    }
}

/// Write counts only grow along the log.
pub proof fn lemma_cnt_mono(log: Seq<LE>, a: int, b: int, j: nat)
    requires
        0 <= a <= b <= log.len(),
    ensures
        cnt(log.take(a), j) <= cnt(log.take(b), j),
    decreases b - a,
{
    if a < b {
        lemma_cnt_mono(log, a, b - 1, j);
        lemma_take_step(log, b);
    }
}

/// Between two positions with the same write count of register j, the register's value does not change.
pub proof fn lemma_same_cnt_same_val(c: Cfg, log: Seq<LE>, a: int, b: int, j: nat)
    requires
        0 <= a <= b <= log.len(),
        cnt(log.take(a), j) == cnt(log.take(b), j),
    ensures
        replay(c, log.take(a)).mem[j as int] == replay(c, log.take(b)).mem[j as int],
    decreases b - a,
{
    if a < b {
        lemma_take_step(log, b);
        lemma_cnt_mono(log, a, b - 1, j);
        assert(log[b - 1] != LE::DW(j));
        lemma_same_cnt_same_val(c, log, a, b - 1, j);
        let p = replay(c, log.take(b - 1));
        let e = log[b - 1];
        assert(replay(c, log.take(b)) == pr_apply(p, e));
        match e {
            LE::DW(r) => {
                assert(r != j);
            },
            _ => {},
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Lemmas about the explanation
// ------------------------------------------------------------------------------------------------

pub proof fn lemma_ex_range_concat(log: Seq<LE>, a: int, b: int, n: int)
    requires
        a <= b <= n,
    ensures
        ex_range(log, a, n) == ex_range(log, a, b) + ex_range(log, b, n),
    decreases n - b,
{
    if b == n {
        assert(ex_range(log, a, b) + ex_range(log, b, n) =~= ex_range(log, a, b));
    } else {
        lemma_ex_range_concat(log, a, b, n - 1);
        let o = ex_label(log, n - 1);
        match o {
            Some(l) => {
                assert((ex_range(log, a, b) + ex_range(log, b, n - 1)).push(l) =~= ex_range(log, a, b) + ex_range(
                    log,
                    b,
                    n - 1,
                ).push(l));
            },
            None => {},
        }
    }
}

pub proof fn lemma_ex_range_frame(log1: Seq<LE>, log2: Seq<LE>, a: int, b: int)
    requires
        forall|x: int| a <= x < b ==> ex_label(log1, x) == ex_label(log2, x),
    ensures
        ex_range(log1, a, b) == ex_range(log2, a, b),
    decreases b - a,
{
    if a < b {
        lemma_ex_range_frame(log1, log2, a, b - 1);
    }
}

pub proof fn lemma_ex_range_quiet(log: Seq<LE>, a: int, b: int, i: nat)
    requires
        0 <= a,
        b <= log.len(),
        forall|x: int| a <= x < b ==> !reader_entry(#[trigger] log[x], i),
    ensures
        forall|y: int| 0 <= y < ex_range(log, a, b).len() ==> !mentions(#[trigger] ex_range(log, a, b)[y], i),
    decreases b - a,
{
    if a < b {
        lemma_ex_range_quiet(log, a, b - 1, i);
        let e = log[b - 1];
        assert(!reader_entry(e, i));
        let prev = ex_range(log, a, b - 1);
        let o = ex_label(log, b - 1);
        match o {
            Some(l) => {
                assert(!mentions(l, i)) by {
                    match e {
                        LE::BR(r) => { assert(r != i); },
                        LE::M1(r) => { assert(r != i); },
                        LE::ER(r, m) => { assert(r != i); },
                        _ => {},
                    }
                }
                assert forall|y: int| 0 <= y < prev.push(l).len() implies !mentions(#[trigger] prev.push(l)[y], i) by {
                    if y < prev.len() {
                        assert(prev.push(l)[y] == prev[y]);
                    }
                }
            },
            None => {},
        }
    }
}

pub proof fn lemma_quiet_not_end(log: Seq<LE>, k: int, i: nat)
    requires
        0 <= k < log.len(),
        quiet(log, k, i),
    ensures
        !will_end(log, k, i),
    decreases log.len() - k,
{
    if k + 1 < log.len() {
        assert(!reader_entry(log[k + 1], i));
        lemma_quiet_not_end(log, k + 1, i);
    }
}

pub open spec fn no_stop(log: Seq<LE>, k: int, i: nat) -> bool {
    forall|x: int| k < x < log.len() ==> !(#[trigger] log[x] == LE::M1(i)) && !is_end(log[x], i)
}

pub proof fn lemma_will_end_push(log: Seq<LE>, e: LE, k: int, i: nat)
    requires
        0 <= k < log.len(),
    ensures
        will_end(log.push(e), k, i) == (if no_stop(log, k, i) { is_end(e, i) } else { will_end(log, k, i) }),
    decreases log.len() - k,
{
    let log2 = log.push(e);
    if k + 1 == log.len() {
        assert(log2[k + 1] == e);
        if e != LE::M1(i) && !is_end(e, i) {
            assert(!will_end(log2, k + 1, i));
        }
    } else {
        assert(log2[k + 1] == log[k + 1]);
        if log[k + 1] != LE::M1(i) && !is_end(log[k + 1], i) {
            lemma_will_end_push(log, e, k + 1, i);
            if no_stop(log, k + 1, i) {
                assert forall|x: int| k < x < log.len() implies !(#[trigger] log[x] == LE::M1(i)) && !is_end(
                    log[x],
                    i,
                ) by {
                    if x > k + 1 {
                        assert(!(log[x] == LE::M1(i)) && !is_end(log[x], i));
                    }
                }
            } else {
                assert(!no_stop(log, k, i));
            }
        } else {
            assert(!no_stop(log, k, i));
        }
    }
}

/// The explanation's state, without the readers' istate, is the log's replay, at every position.
pub proof fn lemma_projection(c: Cfg, log: Seq<LE>, n: int)
    requires
        0 <= n <= log.len(),
    ensures
        proj(l_run(c, ex_range(log, 0, n))) == replay(c, log.take(n)),
        l_run(c, ex_range(log, 0, n)).rst.len() == c.nr,
    decreases n,
{
    if n == 0 {
        assert(log.take(0) =~= Seq::<LE>::empty());
    } else {
        lemma_projection(c, log, n - 1);
        lemma_take_step(log, n);
        let s = l_run(c, ex_range(log, 0, n - 1));
        let o = ex_label(log, n - 1);
        match o {
            Some(l) => {
                lemma_l_push(c, ex_range(log, 0, n - 1), l);
            },
            None => {},
        }
    }
}

/// The explanation's visible events are the log's.
pub proof fn lemma_ex_trace(log: Seq<LE>, n: int)
    requires
        0 <= n <= log.len(),
    ensures
        l_trace(ex_range(log, 0, n)) == log_trace(log.take(n)),
    decreases n,
{
    if n == 0 {
        assert(log.take(0) =~= Seq::<LE>::empty());
    } else {
        lemma_ex_trace(log, n - 1);
        lemma_take_step(log, n);
        let o = ex_label(log, n - 1);
        match o {
            Some(l) => {
                lemma_l_push(ex_cfg(), ex_range(log, 0, n - 1), l);
            },
            None => {
                assert(l_trace(ex_range(log, 0, n - 1)) + log_ev(log[n - 1]) =~= l_trace(ex_range(log, 0, n - 1)));
            },
        }
    }
}

/// `lemma_l_push` needs a configuration for `l_run`, but the trace does not depend on it.
pub open spec fn ex_cfg() -> Cfg {
    Cfg { nr: 0, nw: 0 }
}

/// The step a newly appended entry that ends no read stands for.
pub open spec fn new_label(e: LE) -> Option<LL> {
    match e {
        LE::BW(j, v) => Some(LL::BeginWr(j, v)),
        LE::DW(j) => Some(LL::DoWr(j)),
        LE::EW(j) => Some(LL::EndWr(j)),
        LE::BR(i) => Some(LL::BeginRd(i)),
        _ => None,
    }
}

/// Appending an entry that ends no read leaves every earlier position's step as it was.
pub proof fn lemma_push_neutral(log: Seq<LE>, e: LE)
    requires
        !(e is ER),
    ensures
        explain(log.push(e)) == opt_push(explain(log), ex_label(log.push(e), log.len() as int)),
        ex_label(log.push(e), log.len() as int) == new_label(e),
{
    let log2 = log.push(e);
    let n = log.len() as int;
    assert forall|x: int| 0 <= x < n implies ex_label(log2, x) == ex_label(log, x) by {
        assert(log2[x] == log[x]);
        match log[x] {
            LE::M1(i) => {
                lemma_will_end_push(log, e, x, i);
                if no_stop(log, x, i) {
                    if will_end(log, x, i) {
                        lemma_no_stop_not_end(log, x, i);
                    }
                }
            },
            _ => {},
        }
    }
    lemma_ex_range_frame(log2, log, 0, n);
    match e {
        LE::M1(i) => {
            assert(!will_end(log2, n, i));
        },
        _ => {},
    }
}

pub proof fn lemma_no_stop_not_end(log: Seq<LE>, k: int, i: nat)
    requires
        0 <= k < log.len(),
        no_stop(log, k, i),
    ensures
        !will_end(log, k, i),
    decreases log.len() - k,
{
    if k + 1 < log.len() {
        assert(!(log[k + 1] == LE::M1(i)) && !is_end(log[k + 1], i));
        lemma_no_stop_not_end(log, k + 1, i);
    }
}

/// Appending the end of reader i's read turns its last mark into its DoRd; nothing else changes.
pub proof fn lemma_push_end(log: Seq<LE>, i: nat, m: Mem, k: int)
    requires
        0 <= k < log.len(),
        log[k] == LE::M1(i),
        quiet(log, k, i),
    ensures
        explain(log) == ex_range(log, 0, k) + ex_range(log, k + 1, log.len() as int),
        explain(log.push(LE::ER(i, m))) == (ex_range(log, 0, k).push(LL::DoRd(i)) + ex_range(
            log,
            k + 1,
            log.len() as int,
        )).push(LL::EndRd(i, m)),
        forall|y: int|
            0 <= y < ex_range(log, k + 1, log.len() as int).len() ==> !mentions(
                #[trigger] ex_range(log, k + 1, log.len() as int)[y],
                i,
            ),
{
    let e = LE::ER(i, m);
    let log2 = log.push(e);
    let n = log.len() as int;
    // every other position keeps its step
    assert forall|x: int| 0 <= x < n && x != k implies ex_label(log2, x) == ex_label(log, x) by {
        assert(log2[x] == log[x]);
        match log[x] {
            LE::M1(r) => {
                lemma_will_end_push(log, e, x, r);
                if no_stop(log, x, r) {
                    if r == i {
                        if x < k {
                            assert(log[k] == LE::M1(i));
                            assert(!no_stop(log, x, r));
                        } else {
                            assert(x > k);
                            assert(reader_entry(log[x], i));
                        }
                    } else {
                        assert(!is_end(e, r));
                        if will_end(log, x, r) {
                            lemma_no_stop_not_end(log, x, r);
                        }
                    }
                }
            },
            _ => {},
        }
    }
    // the mark becomes the read's DoRd
    lemma_quiet_not_end(log, k, i);
    lemma_will_end_push(log, e, k, i);
    assert(no_stop(log, k, i)) by {
        assert forall|x: int| k < x < log.len() implies !(#[trigger] log[x] == LE::M1(i)) && !is_end(log[x], i) by {
            assert(!reader_entry(log[x], i));
        }
    }
    assert(ex_label(log, k) == None::<LL>);
    assert(ex_label(log2, k) == Some(LL::DoRd(i)));
    lemma_ex_range_frame(log2, log, 0, k);
    lemma_ex_range_frame(log2, log, k + 1, n);
    lemma_ex_range_concat(log, 0, k + 1, n);
    lemma_ex_range_concat(log2, 0, k + 1, n);
    assert(ex_range(log, 0, k + 1) == ex_range(log, 0, k));
    assert(ex_range(log2, 0, k + 1) == ex_range(log2, 0, k).push(LL::DoRd(i)));
    assert(log2[n] == e);
    assert(ex_label(log2, n) == Some(LL::EndRd(i, m)));
    assert forall|x: int| k + 1 <= x < n implies !reader_entry(#[trigger] log[x], i) by {}
    lemma_ex_range_quiet(log, k + 1, n, i);
}

// ------------------------------------------------------------------------------------------------
// Retroactive placement on LinearSnapshot: insert a DoRd in the past
// ------------------------------------------------------------------------------------------------

pub open spec fn set_rst(s: LS, i: nat, r: RSt) -> LS {
    LS { rst: s.rst.update(i as int, r), ..s }
}

/// A step that does not mention reader i neither reads nor writes its istate.
pub proof fn lemma_step_frame(c: Cfg, s: LS, l: LL, i: nat, r: RSt)
    requires
        !mentions(l, i),
        i < s.rst.len(),
    ensures
        l_enabled(c, set_rst(s, i, r), l) == l_enabled(c, s, l),
        l_apply(c, set_rst(s, i, r), l) == set_rst(l_apply(c, s, l), i, r),
        l_apply(c, s, l).rif[i as int] == s.rif[i as int],
        l_apply(c, s, l).rst[i as int] == s.rst[i as int],
        l_apply(c, s, l).rst.len() == s.rst.len(),
{
    match l {
        LL::BeginRd(r2) => {
            assert(l_apply(c, set_rst(s, i, r), l).rst =~= set_rst(l_apply(c, s, l), i, r).rst);
        },
        LL::DoRd(r2) => {
            assert(l_apply(c, set_rst(s, i, r), l).rst =~= set_rst(l_apply(c, s, l), i, r).rst);
        },
        _ => {},
    }
}

/// R7 on this spec: when reader i is mid-read at the end and nothing after position |pre| touches it, its DoRd
/// can be placed right after `pre`. The read then returns the memory as it was there.
pub proof fn lemma_insert_dord(c: Cfg, pre: Seq<LL>, post: Seq<LL>, i: nat)
    requires
        l_valid(c, pre + post),
        i < c.nr,
        i < l_run(c, pre + post).rst.len(),
        l_run(c, pre + post).rif[i as int] is Reading,
        l_run(c, pre + post).rst[i as int] is Cmd,
        forall|y: int| 0 <= y < post.len() ==> !mentions(#[trigger] post[y], i),
    ensures
        l_valid(c, pre.push(LL::DoRd(i)) + post),
        l_run(c, pre.push(LL::DoRd(i)) + post) == set_rst(l_run(c, pre + post), i, RSt::Out(l_run(c, pre).mem)),
    decreases post.len(),
{
    if post.len() == 0 {
        assert(pre + post =~= pre);
        assert(pre.push(LL::DoRd(i)) + post =~= pre.push(LL::DoRd(i)));
        lemma_l_push(c, pre, LL::DoRd(i));
        assert(l_apply(c, l_run(c, pre), LL::DoRd(i)) == set_rst(l_run(c, pre), i, RSt::Out(l_run(c, pre).mem)));
    } else {
        let post1 = post.drop_last();
        let x = post.last();
        assert(pre + post =~= (pre + post1).push(x));
        assert(pre.push(LL::DoRd(i)) + post =~= (pre.push(LL::DoRd(i)) + post1).push(x));
        lemma_l_push(c, pre + post1, x);
        lemma_l_push(c, pre.push(LL::DoRd(i)) + post1, x);
        assert(!mentions(x, i)) by {
            assert(x == post[post.len() - 1]);
        }
        let s1 = l_run(c, pre + post1);
        lemma_projection_len(c, pre + post1);
        lemma_step_frame(c, s1, x, i, RSt::Out(l_run(c, pre).mem));
        assert forall|y: int| 0 <= y < post1.len() implies !mentions(#[trigger] post1[y], i) by {
            assert(post1[y] == post[y]);
        }
        lemma_insert_dord(c, pre, post1, i);
    }
}

pub proof fn lemma_projection_len(c: Cfg, ls: Seq<LL>)
    ensures
        l_run(c, ls).rst.len() == c.nr,
        l_run(c, ls).rif.len() == c.nr,
        l_run(c, ls).mem.len() == c.nw,
    decreases ls.len(),
{
    if ls.len() > 0 {
        lemma_projection_len(c, ls.drop_last());
    }
}

// ------------------------------------------------------------------------------------------------
// The double collect: equal scans read the memory as it was at the mark
// ------------------------------------------------------------------------------------------------

pub proof fn lemma_double_collect(c: Cfg, s: AS, log: Seq<LE>, i: int)
    requires
        inv(c, s, log),
        0 <= i < c.nr,
        s.rif[i] is Reading,
        full(c, s.rd1[i]),
        full(c, s.rd2[i]),
        s.rd1[i] == s.rd2[i],
    ensures
        replay(c, log.take(last_of(log, LE::M1(i as nat)))).mem == vals(c, s.rd1[i]),
{
    let p = replay(c, log);
    let ls = l_run(c, explain(log));
    let k = last_of(log, LE::M1(i as nat));
    assert(reader_ok(c, s, p, ls.rst, log, i));
    lemma_last_of_bounds(log, LE::M1(i as nat));
    let pk = replay(c, log.take(k));
    lemma_replay_wf(c, log.take(k));
    assert forall|j: int| 0 <= j < c.nw implies pk.mem[j] == #[trigger] vals(c, s.rd1[i])[j] by {
        assert(r1_ok(c, s, log, i, j));
        assert(r2_ok(c, s, log, i, j));
        assert(s.rd1[i][j] is Some);
        let x = last_of(log, LE::R1(i as nat, j as nat));
        let y = last_of(log, LE::R2(i as nat, j as nat));
        assert(snap(c, log, x, j as nat) == snap(c, log, y, j as nat));
        lemma_cnt_mono(log, x, k, j as nat);
        lemma_cnt_mono(log, k, y, j as nat);
        lemma_same_cnt_same_val(c, log, x, k, j as nat);
    }
    assert(pk.mem =~= vals(c, s.rd1[i]));
}

// ------------------------------------------------------------------------------------------------
// The induction
// ------------------------------------------------------------------------------------------------

pub open spec fn touches(e: LE, i: nat) -> bool {
    match e {
        LE::BR(r) => r == i,
        LE::R1(r, j) => r == i,
        LE::M1(r) => r == i,
        LE::R2(r, j) => r == i,
        LE::RT(r) => r == i,
        LE::ER(r, m) => r == i,
        _ => false,
    }
}

pub open spec fn wtouches(e: LE, j: nat) -> bool {
    match e {
        LE::BW(r, v) => r == j,
        LE::DW(r) => r == j,
        LE::EW(r) => r == j,
        _ => false,
    }
}

pub proof fn lemma_proj_full(c: Cfg, log: Seq<LE>)
    ensures
        proj(l_run(c, explain(log))) == replay(c, log),
        l_run(c, explain(log)).rst.len() == c.nr,
{
    lemma_projection(c, log, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
}

/// A reader the appended entry is not about keeps its invariant.
pub proof fn lemma_reader_frame(
    c: Cfg,
    s: AS,
    s2: AS,
    p: PS,
    p2: PS,
    rst: Seq<RSt>,
    rst2: Seq<RSt>,
    log: Seq<LE>,
    e: LE,
    i: int,
)
    requires
        0 <= i < c.nr,
        reader_ok(c, s, p, rst, log, i),
        s2.rif[i] == s.rif[i],
        s2.rd1[i] == s.rd1[i],
        s2.rd2[i] == s.rd2[i],
        p2.rif[i] == p.rif[i],
        rst2[i] == rst[i],
        !touches(e, i as nat),
    ensures
        reader_ok(c, s2, p2, rst2, log.push(e), i),
{
    let log2 = log.push(e);
    lemma_last_of_push(log, e, LE::M1(i as nat));
    if s.rif[i] is Reading {
        assert forall|j: int| 0 <= j < c.nw implies #[trigger] r1_ok(c, s2, log2, i, j) by {
            assert(r1_ok(c, s, log, i, j));
            lemma_last_of_push(log, e, LE::R1(i as nat, j as nat));
            if s.rd1[i][j] is Some {
                lemma_take_push(log, e, last_of(log, LE::R1(i as nat, j as nat)));
            }
        }
        assert forall|j: int| 0 <= j < c.nw implies #[trigger] r2_ok(c, s2, log2, i, j) by {
            assert(r2_ok(c, s, log, i, j));
            lemma_last_of_push(log, e, LE::R2(i as nat, j as nat));
            if s.rd2[i][j] is Some {
                lemma_take_push(log, e, last_of(log, LE::R2(i as nat, j as nat)));
            }
        }
        if full(c, s.rd1[i]) {
            let k = last_of(log, LE::M1(i as nat));
            assert forall|x: int| k < x < log2.len() implies !reader_entry(#[trigger] log2[x], i as nat) by {
                if x < log.len() {
                    assert(log2[x] == log[x]);
                } else {
                    assert(log2[x] == e);
                }
            }
        }
    }
}

/// A writer the appended entry is not about keeps its invariant.
pub proof fn lemma_writer_frame(c: Cfg, s: AS, s2: AS, p: PS, p2: PS, log: Seq<LE>, e: LE, j: int)
    requires
        0 <= j < c.nw,
        writer_ok(c, s, p, log, j),
        s2.imem[j] == s.imem[j],
        s2.wrnum[j] == s.wrnum[j],
        s2.wif[j] == s.wif[j],
        p2.mem[j] == p.mem[j],
        p2.wif[j] == p.wif[j],
        p2.wst[j] == p.wst[j],
        !wtouches(e, j as nat),
    ensures
        writer_ok(c, s2, p2, log.push(e), j),
{
    lemma_cnt_push(log, e, j as nat);
}

pub proof fn lemma_init(c: Cfg)
    requires
        c.nw > 0,
    ensures
        inv(c, a_init(c), Seq::empty()),
{
    let log = Seq::<LE>::empty();
    let s = a_init(c);
    lemma_proj_full(c, log);
    let ls = l_run(c, explain(log));
    assert(explain(log) == Seq::<LL>::empty());
    assert forall|j: int| 0 <= j < c.nw implies #[trigger] writer_ok(c, s, replay(c, log), log, j) by {}
    assert forall|i: int| 0 <= i < c.nr implies #[trigger] reader_ok(c, s, replay(c, log), ls.rst, log, i) by {}
}

pub proof fn lemma_step_writer(c: Cfg, s: AS, log: Seq<LE>, l: AL)
    requires
        inv(c, s, log),
        a_enabled(c, s, l),
        l is BeginWr || l is DoWr || l is EndWr,
    ensures
        inv(c, a_apply(c, s, l), log + entries(c, s, l)),
{
    let s2 = a_apply(c, s, l);
    let e = entries(c, s, l)[0];
    let log2 = log.push(e);
    assert(log + entries(c, s, l) =~= log2);
    let p = replay(c, log);
    let p2 = replay(c, log2);
    let ls = l_run(c, explain(log));
    lemma_proj_full(c, log);
    lemma_proj_full(c, log2);
    lemma_push_neutral(log, e);
    lemma_replay_push(c, log, e);
    lemma_replay_wf(c, log2);
    let lbl = new_label(e)->Some_0;
    lemma_l_push(c, explain(log), lbl);
    let ls2 = l_run(c, explain(log2));
    let jj: int = match l {
        AL::BeginWr(j, v) => j as int,
        AL::DoWr(j) => j as int,
        AL::EndWr(j) => j as int,
        _ => 0,
    };
    assert(writer_ok(c, s, p, log, jj));
    assert(l_enabled(c, ls, lbl));
    assert forall|j: int| 0 <= j < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, j) by {
        assert(writer_ok(c, s, p, log, j));
        lemma_cnt_push(log, e, j as nat);
        if j != jj {
            lemma_writer_frame(c, s, s2, p, p2, log, e, j);
        }
    }
    assert forall|i: int| 0 <= i < c.nr implies #[trigger] reader_ok(c, s2, p2, ls2.rst, log2, i) by {
        assert(reader_ok(c, s, p, ls.rst, log, i));
        lemma_reader_frame(c, s, s2, p, p2, ls.rst, ls2.rst, log, e, i);
    }
}

pub proof fn lemma_step_begin_rd(c: Cfg, s: AS, log: Seq<LE>, i: nat)
    requires
        inv(c, s, log),
        a_enabled(c, s, AL::BeginRd(i)),
    ensures
        inv(c, a_apply(c, s, AL::BeginRd(i)), log + entries(c, s, AL::BeginRd(i))),
{
    let l = AL::BeginRd(i);
    let s2 = a_apply(c, s, l);
    let e = LE::BR(i);
    let log2 = log.push(e);
    assert(log + entries(c, s, l) =~= log2);
    let p = replay(c, log);
    let p2 = replay(c, log2);
    let ls = l_run(c, explain(log));
    lemma_proj_full(c, log);
    lemma_proj_full(c, log2);
    lemma_push_neutral(log, e);
    lemma_replay_push(c, log, e);
    lemma_replay_wf(c, log2);
    let lbl = LL::BeginRd(i);
    lemma_l_push(c, explain(log), lbl);
    let ls2 = l_run(c, explain(log2));
    assert(reader_ok(c, s, p, ls.rst, log, i as int));
    assert forall|j: int| 0 <= j < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, j) by {
        assert(writer_ok(c, s, p, log, j));
        lemma_writer_frame(c, s, s2, p, p2, log, e, j);
    }
    assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_ok(c, s2, p2, ls2.rst, log2, r) by {
        assert(reader_ok(c, s, p, ls.rst, log, r));
        if r != i {
            lemma_reader_frame(c, s, s2, p, p2, ls.rst, ls2.rst, log, e, r);
        } else {
            assert(s2.rd1[r] == empty_scan(c));
            assert(!full(c, s2.rd1[r])) by {
                assert(s2.rd1[r][0] is None);
            }
            assert forall|j: int| 0 <= j < c.nw implies #[trigger] r1_ok(c, s2, log2, r, j) by {
                assert(s2.rd1[r][j] is None);
            }
            assert forall|j: int| 0 <= j < c.nw implies #[trigger] r2_ok(c, s2, log2, r, j) by {
                assert(s2.rd2[r][j] is None);
            }
        }
    }
}

pub proof fn lemma_step_rd1(c: Cfg, s: AS, log: Seq<LE>, i: nat, j: nat)
    requires
        inv(c, s, log),
        a_enabled(c, s, AL::Rd1(i, j)),
    ensures
        inv(c, a_apply(c, s, AL::Rd1(i, j)), log + entries(c, s, AL::Rd1(i, j))),
{
    let l = AL::Rd1(i, j);
    let s2 = a_apply(c, s, l);
    let e = LE::R1(i, j);
    let log1 = log.push(e);
    let p = replay(c, log);
    let ls = l_run(c, explain(log));
    lemma_proj_full(c, log);
    lemma_push_neutral(log, e);
    lemma_replay_push(c, log, e);
    assert(replay(c, log1) == p);
    assert(explain(log1) == explain(log));
    let ii = i as int;
    assert(reader_ok(c, s, p, ls.rst, log, ii));
    assert(writer_ok(c, s, p, log, j as int));
    // the pair read is the register just before the new entry
    lemma_last_of_push(log, e, e);
    assert(log1.take(log.len() as int) =~= log);
    assert(snap(c, log1, log.len() as int, j) == s.imem[j as int]);
    // rd2 is empty: its entries need a full first scan
    assert forall|jj: int| 0 <= jj < c.nw implies s.rd2[ii][jj] is None by {
        assert(r2_ok(c, s, log, ii, jj));
        if s.rd2[ii][jj] is Some {
            assert(s.rd1[ii][j as int] is Some);
        }
    }
    if full(c, s2.rd1[ii]) {
        let e2 = LE::M1(i);
        let log2 = log1.push(e2);
        assert(log + entries(c, s, l) =~= log2);
        lemma_push_neutral(log1, e2);
        lemma_replay_push(c, log1, e2);
        lemma_proj_full(c, log2);
        lemma_replay_wf(c, log2);
        assert(explain(log2) == explain(log));
        let p2 = replay(c, log2);
        let ls2 = l_run(c, explain(log2));
        assert(p2 == p);
        assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, w) by {
            assert(writer_ok(c, s, p, log, w));
            lemma_cnt_push(log, e, w as nat);
            lemma_cnt_push(log1, e2, w as nat);
        }
        assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_ok(c, s2, p2, ls2.rst, log2, r) by {
            assert(reader_ok(c, s, p, ls.rst, log, r));
            if r != ii {
                lemma_reader_frame(c, s, s2, p, p, ls.rst, ls.rst, log, e, r);
                lemma_reader_frame(c, s2, s2, p, p2, ls.rst, ls2.rst, log1, e2, r);
            } else {
                lemma_last_of_push(log1, e2, e2);
                assert forall|jj: int| 0 <= jj < c.nw implies #[trigger] r1_ok(c, s2, log2, ii, jj) by {
                    assert(r1_ok(c, s, log, ii, jj));
                    lemma_last_of_push(log, e, LE::R1(i, jj as nat));
                    lemma_last_of_push(log1, e2, LE::R1(i, jj as nat));
                    lemma_last_of_bounds(log, LE::R1(i, jj as nat));
                    if jj != j as int {
                        if s.rd1[ii][jj] is Some {
                            let x = last_of(log, LE::R1(i, jj as nat));
                            lemma_take_push(log, e, x);
                            lemma_take_push(log1, e2, x);
                        }
                    } else {
                        lemma_take_push(log1, e2, log.len() as int);
                    }
                }
                assert forall|jj: int| 0 <= jj < c.nw implies #[trigger] r2_ok(c, s2, log2, ii, jj) by {
                    assert(s2.rd2[ii][jj] is None);
                }
                assert forall|x: int| last_of(log2, e2) < x < log2.len() implies !reader_entry(
                    #[trigger] log2[x],
                    i,
                ) by {}
            }
        }
    } else {
        let log2 = log1;
        assert(log + entries(c, s, l) =~= log2);
        lemma_proj_full(c, log2);
        lemma_replay_wf(c, log2);
        let p2 = replay(c, log2);
        let ls2 = l_run(c, explain(log2));
        assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, w) by {
            assert(writer_ok(c, s, p, log, w));
            lemma_writer_frame(c, s, s2, p, p2, log, e, w);
        }
        assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_ok(c, s2, p2, ls2.rst, log2, r) by {
            assert(reader_ok(c, s, p, ls.rst, log, r));
            if r != ii {
                lemma_reader_frame(c, s, s2, p, p2, ls.rst, ls2.rst, log, e, r);
            } else {
                assert forall|jj: int| 0 <= jj < c.nw implies #[trigger] r1_ok(c, s2, log2, ii, jj) by {
                    assert(r1_ok(c, s, log, ii, jj));
                    lemma_last_of_push(log, e, LE::R1(i, jj as nat));
                    if jj != j as int {
                        if s.rd1[ii][jj] is Some {
                            lemma_take_push(log, e, last_of(log, LE::R1(i, jj as nat)));
                        }
                    }
                }
                assert forall|jj: int| 0 <= jj < c.nw implies #[trigger] r2_ok(c, s2, log2, ii, jj) by {
                    assert(s2.rd2[ii][jj] is None);
                }
            }
        }
    }
}

pub proof fn lemma_step_rd2(c: Cfg, s: AS, log: Seq<LE>, i: nat, j: nat)
    requires
        inv(c, s, log),
        a_enabled(c, s, AL::Rd2(i, j)),
    ensures
        inv(c, a_apply(c, s, AL::Rd2(i, j)), log + entries(c, s, AL::Rd2(i, j))),
{
    let l = AL::Rd2(i, j);
    let s2 = a_apply(c, s, l);
    let e = LE::R2(i, j);
    let log2 = log.push(e);
    assert(log + entries(c, s, l) =~= log2);
    let p = replay(c, log);
    let ls = l_run(c, explain(log));
    lemma_proj_full(c, log);
    lemma_push_neutral(log, e);
    lemma_replay_push(c, log, e);
    lemma_proj_full(c, log2);
    lemma_replay_wf(c, log2);
    let p2 = replay(c, log2);
    let ls2 = l_run(c, explain(log2));
    let ii = i as int;
    assert(reader_ok(c, s, p, ls.rst, log, ii));
    assert(writer_ok(c, s, p, log, j as int));
    lemma_last_of_push(log, e, e);
    lemma_last_of_push(log, e, LE::M1(i));
    lemma_last_of_bounds(log, LE::M1(i));
    assert(log2.take(log.len() as int) =~= log);
    assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, w) by {
        assert(writer_ok(c, s, p, log, w));
        lemma_writer_frame(c, s, s2, p, p2, log, e, w);
    }
    assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_ok(c, s2, p2, ls2.rst, log2, r) by {
        assert(reader_ok(c, s, p, ls.rst, log, r));
        if r != ii {
            lemma_reader_frame(c, s, s2, p, p2, ls.rst, ls2.rst, log, e, r);
        } else {
            assert forall|jj: int| 0 <= jj < c.nw implies #[trigger] r1_ok(c, s2, log2, ii, jj) by {
                assert(r1_ok(c, s, log, ii, jj));
                lemma_last_of_push(log, e, LE::R1(i, jj as nat));
                if s.rd1[ii][jj] is Some {
                    lemma_take_push(log, e, last_of(log, LE::R1(i, jj as nat)));
                }
            }
            assert forall|jj: int| 0 <= jj < c.nw implies #[trigger] r2_ok(c, s2, log2, ii, jj) by {
                assert(r2_ok(c, s, log, ii, jj));
                lemma_last_of_push(log, e, LE::R2(i, jj as nat));
                if jj != j as int && s.rd2[ii][jj] is Some {
                    lemma_take_push(log, e, last_of(log, LE::R2(i, jj as nat)));
                }
            }
            let k = last_of(log, LE::M1(i));
            assert forall|x: int| k < x < log2.len() implies !reader_entry(#[trigger] log2[x], i) by {
                if x < log.len() {
                    assert(log2[x] == log[x]);
                }
            }
        }
    }
}

pub proof fn lemma_step_retry(c: Cfg, s: AS, log: Seq<LE>, i: nat)
    requires
        inv(c, s, log),
        a_enabled(c, s, AL::Retry(i)),
    ensures
        inv(c, a_apply(c, s, AL::Retry(i)), log + entries(c, s, AL::Retry(i))),
{
    let l = AL::Retry(i);
    let s2 = a_apply(c, s, l);
    let e = LE::RT(i);
    let log2 = log.push(e);
    assert(log + entries(c, s, l) =~= log2);
    let p = replay(c, log);
    let ls = l_run(c, explain(log));
    lemma_proj_full(c, log);
    lemma_push_neutral(log, e);
    lemma_replay_push(c, log, e);
    lemma_proj_full(c, log2);
    lemma_replay_wf(c, log2);
    let p2 = replay(c, log2);
    let ls2 = l_run(c, explain(log2));
    let ii = i as int;
    assert(reader_ok(c, s, p, ls.rst, log, ii));
    assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, w) by {
        assert(writer_ok(c, s, p, log, w));
        lemma_writer_frame(c, s, s2, p, p2, log, e, w);
    }
    assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_ok(c, s2, p2, ls2.rst, log2, r) by {
        assert(reader_ok(c, s, p, ls.rst, log, r));
        if r != ii {
            lemma_reader_frame(c, s, s2, p, p2, ls.rst, ls2.rst, log, e, r);
        } else {
            assert(!full(c, s2.rd1[r])) by {
                assert(s2.rd1[r][0] is None);
            }
            assert forall|jj: int| 0 <= jj < c.nw implies #[trigger] r1_ok(c, s2, log2, ii, jj) by {
                assert(s2.rd1[ii][jj] is None);
            }
            assert forall|jj: int| 0 <= jj < c.nw implies #[trigger] r2_ok(c, s2, log2, ii, jj) by {
                assert(s2.rd2[ii][jj] is None);
            }
        }
    }
}

/// The end of a read: its DoRd goes back to the mark, where the memory was what the two scans read.
pub proof fn lemma_step_end_rd(c: Cfg, s: AS, log: Seq<LE>, i: nat, m: Mem)
    requires
        inv(c, s, log),
        a_enabled(c, s, AL::EndRd(i, m)),
    ensures
        inv(c, a_apply(c, s, AL::EndRd(i, m)), log + entries(c, s, AL::EndRd(i, m))),
{
    let l = AL::EndRd(i, m);
    let s2 = a_apply(c, s, l);
    let e = LE::ER(i, m);
    let log2 = log.push(e);
    assert(log + entries(c, s, l) =~= log2);
    let ii = i as int;
    let p = replay(c, log);
    let ls = l_run(c, explain(log));
    lemma_proj_full(c, log);
    assert(reader_ok(c, s, p, ls.rst, log, ii));
    let k = last_of(log, LE::M1(i));
    lemma_last_of_bounds(log, LE::M1(i));
    // the explanation with the DoRd placed at the mark
    lemma_push_end(log, i, m, k);
    let pre = ex_range(log, 0, k);
    let post = ex_range(log, k + 1, log.len() as int);
    lemma_insert_dord(c, pre, post, i);
    lemma_projection(c, log, k);
    lemma_double_collect(c, s, log, ii);
    let mid = pre.push(LL::DoRd(i)) + post;
    let ls1 = l_run(c, mid);
    assert(ls1.rst[ii] == RSt::Out(m));
    lemma_l_push(c, mid, LL::EndRd(i, m));
    assert(explain(log2) == mid.push(LL::EndRd(i, m)));
    let ls2 = l_run(c, explain(log2));
    lemma_replay_push(c, log, e);
    lemma_proj_full(c, log2);
    lemma_replay_wf(c, log2);
    let p2 = replay(c, log2);
    assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, w) by {
        assert(writer_ok(c, s, p, log, w));
        lemma_writer_frame(c, s, s2, p, p2, log, e, w);
    }
    assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_ok(c, s2, p2, ls2.rst, log2, r) by {
        assert(reader_ok(c, s, p, ls.rst, log, r));
        if r != ii {
            lemma_reader_frame(c, s, s2, p, p2, ls.rst, ls2.rst, log, e, r);
        }
    }
}

pub proof fn lemma_step(c: Cfg, s: AS, log: Seq<LE>, l: AL)
    requires
        inv(c, s, log),
        a_enabled(c, s, l),
    ensures
        inv(c, a_apply(c, s, l), log + entries(c, s, l)),
{
    match l {
        AL::BeginRd(i) => lemma_step_begin_rd(c, s, log, i),
        AL::Rd1(i, j) => lemma_step_rd1(c, s, log, i, j),
        AL::Rd2(i, j) => lemma_step_rd2(c, s, log, i, j),
        AL::Retry(i) => lemma_step_retry(c, s, log, i),
        AL::EndRd(i, m) => lemma_step_end_rd(c, s, log, i, m),
        _ => lemma_step_writer(c, s, log, l),
    }
}

pub proof fn lemma_entries_trace(c: Cfg, s: AS, log: Seq<LE>, l: AL)
    ensures
        log_trace(log + entries(c, s, l)) == log_trace(log) + a_vis(l),
{
    let es = entries(c, s, l);
    lemma_log_trace_push(log, es[0]);
    if es.len() == 2 {
        lemma_log_trace_push(log.push(es[0]), es[1]);
        assert(log + es =~= log.push(es[0]).push(es[1]));
        assert(log_trace(log) + log_ev(es[0]) + log_ev(es[1]) =~= log_trace(log) + a_vis(l));
    } else {
        assert(log + es =~= log.push(es[0]));
        assert(log_trace(log) + log_ev(es[0]) =~= log_trace(log) + a_vis(l));
    }
}

pub proof fn lemma_run(c: Cfg, als: Seq<AL>)
    requires
        c.nw > 0,
        a_valid(c, als),
    ensures
        inv(c, a_run(c, als), log_of(c, als)),
        log_trace(log_of(c, als)) == a_trace(als),
    decreases als.len(),
{
    if als.len() == 0 {
        lemma_init(c);
    } else {
        let prev = als.drop_last();
        lemma_run(c, prev);
        lemma_a_push(c, prev, als.last());
        assert(prev.push(als.last()) =~= als);
        lemma_step(c, a_run(c, prev), log_of(c, prev), als.last());
        lemma_entries_trace(c, a_run(c, prev), log_of(c, prev), als.last());
    }
}

/// The theorem: every execution of AfekSimplified has a LinearSnapshot execution with the same visible events.
pub proof fn theorem_log(c: Cfg, als: Seq<AL>) -> (lls: Seq<LL>)
    requires
        c.nw > 0,
        a_valid(c, als),
    ensures
        l_valid(c, lls),
        l_trace(lls) == a_trace(als),
{
    lemma_run(c, als);
    let log = log_of(c, als);
    lemma_ex_trace(log, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
    explain(log)
}

} // verus!
