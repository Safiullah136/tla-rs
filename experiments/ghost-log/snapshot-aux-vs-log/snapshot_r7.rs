//! The snapshot example on the R7 library (`r7.rs`): what the instance writes once the placement rule is in the
//! library. Compare `logged.rs`, the same proof with the rule proved in place.
//!
//! What a reviewer reads here (the rest is checked): §1 the instrumentation (`LE`, `entries`, `log_ev`) and §3
//! the coupling (`inv` and its clauses: StateMatch, with `l_valid(explain(log))` as LogRefines). The replay and
//! the theorem are the library's (`r7::replay`, `r7::theorem`). §2 instantiates the library's two traits: the
//! classification of entries, the split of a spec state, the implementation's steps, with the obligations
//! O1-O6 and I1-I4 proved. §4-§5 are the proof.
use vstd::prelude::*;
use crate::model::*;
use crate::r7::{R7, Instance, last_of, count, explain, ex_range, will_end, quiet, touches, dex, run, valid, trace_l, replay, trace_e,
    lemma_last_of_push, lemma_last_of_bounds, lemma_take_push, lemma_take_step, lemma_count_push, lemma_count_mono,
    lemma_push_neutral, lemma_push_end, lemma_insert, lemma_part_stable, lemma_projection, lemma_trace, lemma_replay_push,
    lemma_run_push, theorem};

verus! {

// ================================================================================================
// §1 Instrumentation
// ================================================================================================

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

/// What each step of A appends: its spec-level effect, the reads it made, and a mark where a first scan completes.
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

/// The visible events an entry carries.
pub open spec fn log_ev(e: LE) -> Seq<Ev> {
    match e {
        LE::BW(j, v) => seq![Ev::BeginWr(j, v)],
        LE::EW(j) => seq![Ev::EndWr(j)],
        LE::BR(i) => seq![Ev::BeginRd(i)],
        LE::ER(i, m) => seq![Ev::EndRd(i, m)],
        _ => Seq::empty(),
    }
}

// ================================================================================================
// §2 The instance of the library's traits
// ================================================================================================

pub struct Snap;

/// The spec state without any reader's istate: what the log replays to.
pub struct PS {
    pub mem: Mem,
    pub rif: Seq<RIf>,
    pub wif: Seq<WIf>,
    pub wst: Seq<WSt>,
}

pub open spec fn proj(s: LS) -> PS {
    PS { mem: s.mem, rif: s.rif, wif: s.wif, wst: s.wst }
}

/// A reader's private part of the spec state: its interface and its istate.
pub open spec fn rest_of(s: LS, i: nat) -> LS {
    LS { rif: s.rif.update(i as int, RIf::Reading), rst: s.rst.update(i as int, RSt::Cmd), ..s }
}

impl R7 for Snap {
    type C = Cfg;
    type E = LE;
    type L = LL;
    type S = LS;
    type P = nat;
    type Part = (RIf, RSt);
    type Rest = LS;
    type PS = PS;
    type Ev = Ev;

    open spec fn is_mark(e: LE) -> Option<nat> {
        match e {
            LE::M1(i) => Some(i),
            _ => None,
        }
    }

    open spec fn is_end(e: LE) -> Option<nat> {
        match e {
            LE::ER(i, m) => Some(i),
            _ => None,
        }
    }

    open spec fn direct(e: LE) -> Option<LL> {
        match e {
            LE::BW(j, v) => Some(LL::BeginWr(j, v)),
            LE::DW(j) => Some(LL::DoWr(j)),
            LE::EW(j) => Some(LL::EndWr(j)),
            LE::BR(i) => Some(LL::BeginRd(i)),
            LE::ER(i, m) => Some(LL::EndRd(i, m)),
            _ => None,
        }
    }

    open spec fn deferred(i: nat) -> LL {
        LL::DoRd(i)
    }

    open spec fn mentions(l: LL, i: nat) -> bool {
        match l {
            LL::BeginRd(r) => r == i,
            LL::DoRd(r) => r == i,
            LL::EndRd(r, m) => r == i,
            _ => false,
        }
    }

    open spec fn wf(c: Cfg, s: LS) -> bool {
        &&& s.mem.len() == c.nw
        &&& s.rif.len() == c.nr
        &&& s.rst.len() == c.nr
        &&& s.wif.len() == c.nw
        &&& s.wst.len() == c.nw
    }

    open spec fn is_part(c: Cfg, i: nat) -> bool {
        i < c.nr
    }

    open spec fn init(c: Cfg) -> LS {
        l_init(c)
    }

    open spec fn enabled(c: Cfg, s: LS, l: LL) -> bool {
        l_enabled(c, s, l)
    }

    open spec fn apply(c: Cfg, s: LS, l: LL) -> LS {
        l_apply(c, s, l)
    }

    open spec fn vis_l(l: LL) -> Seq<Ev> {
        l_vis(l)
    }

    open spec fn part(s: LS, i: nat) -> (RIf, RSt) {
        (s.rif[i as int], s.rst[i as int])
    }

    open spec fn rest(s: LS, i: nat) -> LS {
        rest_of(s, i)
    }

    open spec fn proj(s: LS) -> PS {
        proj(s)
    }

    open spec fn vis_e(e: LE) -> Seq<Ev> {
        log_ev(e)
    }

    proof fn o1_frame(c: Cfg, s1: LS, s2: LS, l: LL, i: nat) {
        let ii = i as int;
        lemma_rest_fields(s1, s2, i);
        match l {
            LL::BeginRd(r) => {
                let a = l_apply(c, s1, l);
                let b = l_apply(c, s2, l);
                assert(a.rif.update(ii, RIf::Reading) =~= b.rif.update(ii, RIf::Reading));
                assert(a.rst.update(ii, RSt::Cmd) =~= b.rst.update(ii, RSt::Cmd));
            },
            LL::DoRd(r) => {
                let a = l_apply(c, s1, l);
                let b = l_apply(c, s2, l);
                assert(a.rst.update(ii, RSt::Cmd) =~= b.rst.update(ii, RSt::Cmd));
            },
            LL::EndRd(r, m) => {
                let a = l_apply(c, s1, l);
                let b = l_apply(c, s2, l);
                assert(a.rif.update(ii, RIf::Reading) =~= b.rif.update(ii, RIf::Reading));
            },
            _ => {},
        }
    }

    proof fn o2_deferred(c: Cfg, s: LS, i: nat) {
        let ii = i as int;
        assert(l_apply(c, s, LL::DoRd(i)).rst.update(ii, RSt::Cmd) =~= s.rst.update(ii, RSt::Cmd));
    }

    proof fn o3_proj(c: Cfg, s1: LS, s2: LS, l: LL, i: nat) {
    }

    proof fn o6_wf(c: Cfg, s: LS, l: LL) {
    }

    proof fn o4_vis(e: LE, i: nat) {
    }

    proof fn o5_classes(e: LE, p: nat, q: nat) {
    }
}

impl Instance for Snap {
    type AS = AS;
    type AL = AL;

    open spec fn cfg_ok(c: Cfg) -> bool {
        c.nw > 0
    }

    open spec fn a_init(c: Cfg) -> AS {
        crate::model::a_init(c)
    }

    open spec fn a_enabled(c: Cfg, s: AS, l: AL) -> bool {
        crate::model::a_enabled(c, s, l)
    }

    open spec fn a_apply(c: Cfg, s: AS, l: AL) -> AS {
        crate::model::a_apply(c, s, l)
    }

    open spec fn a_vis(l: AL) -> Seq<Ev> {
        crate::model::a_vis(l)
    }

    open spec fn entries(c: Cfg, s: AS, l: AL) -> Seq<LE> {
        entries(c, s, l)
    }

    open spec fn inv(c: Cfg, s: AS, log: Seq<LE>) -> bool {
        inv(c, s, log)
    }

    proof fn i1_init(c: Cfg) {
        lemma_init(c);
    }

    proof fn i2_step(c: Cfg, s: AS, log: Seq<LE>, l: AL) {
        lemma_step(c, s, log, l);
    }

    proof fn i3_refines(c: Cfg, s: AS, log: Seq<LE>) {
        lemma_bridge(c, explain::<Snap>(log));
    }

    proof fn i4_vis(c: Cfg, s: AS, l: AL) {
        let es = entries(c, s, l);
        let e0 = Seq::<LE>::empty();
        lemma_replay_push::<Snap>(c, e0, es[0]);
        assert(trace_e::<Snap>(e0) == Seq::<Ev>::empty());
        if es.len() == 2 {
            lemma_replay_push::<Snap>(c, e0.push(es[0]), es[1]);
            assert(es =~= e0.push(es[0]).push(es[1]));
            assert(Seq::<Ev>::empty() + log_ev(es[0]) + log_ev(es[1]) =~= a_vis(l));
        } else {
            assert(es =~= e0.push(es[0]));
            assert(Seq::<Ev>::empty() + log_ev(es[0]) =~= a_vis(l));
        }
    }
}

/// What equal rests give: equal fields outside the reader's part.
pub proof fn lemma_rest_fields(s1: LS, s2: LS, i: nat)
    requires
        rest_of(s1, i) == rest_of(s2, i),
        i < s1.rif.len(),
        i < s1.rst.len(),
        i < s2.rif.len(),
        i < s2.rst.len(),
    ensures
        s1.mem == s2.mem,
        s1.wif == s2.wif,
        s1.wst == s2.wst,
        s1.rif.len() == s2.rif.len(),
        s1.rst.len() == s2.rst.len(),
        forall|r: int| 0 <= r < s1.rif.len() && r != i ==> s1.rif[r] == s2.rif[r],
        forall|r: int| 0 <= r < s1.rst.len() && r != i ==> s1.rst[r] == s2.rst[r],
{
    let ii = i as int;
    let u1 = s1.rif.update(ii, RIf::Reading);
    let u2 = s2.rif.update(ii, RIf::Reading);
    assert(rest_of(s1, i).rif == u1);
    assert(rest_of(s2, i).rif == u2);
    assert(u1 == u2);
    assert(u1.len() == s1.rif.len());
    assert(u2.len() == s2.rif.len());
    let v1 = s1.rst.update(ii, RSt::Cmd);
    let v2 = s2.rst.update(ii, RSt::Cmd);
    assert(rest_of(s1, i).rst == v1);
    assert(rest_of(s2, i).rst == v2);
    assert(v1 == v2);
    assert(v1.len() == s1.rst.len());
    assert(v2.len() == s2.rst.len());
    assert forall|r: int| 0 <= r < s1.rif.len() && r != i implies s1.rif[r] == s2.rif[r] by {
        assert(s1.rif.update(ii, RIf::Reading)[r] == s2.rif.update(ii, RIf::Reading)[r]);
    }
    assert forall|r: int| 0 <= r < s1.rst.len() && r != i implies s1.rst[r] == s2.rst[r] by {
        assert(s1.rst.update(ii, RSt::Cmd)[r] == s2.rst.update(ii, RSt::Cmd)[r]);
    }
}

/// The library's run of L is the model's.
pub proof fn lemma_bridge(c: Cfg, ls: Seq<LL>)
    ensures
        run::<Snap>(c, ls) == l_run(c, ls),
        valid::<Snap>(c, ls) == l_valid(c, ls),
        trace_l::<Snap>(ls) == l_trace(ls),
    decreases ls.len(),
{
    if ls.len() > 0 {
        lemma_bridge(c, ls.drop_last());
    }
}

// ================================================================================================
// §3 The coupling
// ================================================================================================

/// Register j as A stores it (value, write count), just before log position x.
pub open spec fn snap(c: Cfg, log: Seq<LE>, x: int, j: nat) -> Pair {
    (replay::<Snap>(c, log.take(x)).mem[j as int], count(log.take(x), LE::DW(j)))
}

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

/// StateMatch for a writer: its interface, its register (value and count) and its istate against the replay.
pub open spec fn writer_ok(c: Cfg, s: AS, p: PS, log: Seq<LE>, j: int) -> bool {
    &&& p.wif[j] == s.wif[j]
    &&& s.imem[j] == (p.mem[j], count(log, LE::DW(j as nat)))
    &&& s.wif[j] is Idle ==> s.wrnum[j] == s.imem[j].1
    &&& s.wif[j] is Writing ==> (s.wrnum[j] == s.imem[j].1 + 1 || s.wrnum[j] == s.imem[j].1)
    &&& p.wst[j] == (if s.wif[j] is Writing && s.wrnum[j] != s.imem[j].1 {
        WSt::Cmd(s.wif[j]->Writing_0)
    } else {
        WSt::Out
    })
}

/// A first-scan slot holds the register as it was at the slot's read, which precedes the mark.
pub open spec fn r1_ok(c: Cfg, s: AS, log: Seq<LE>, i: int, j: int) -> bool {
    s.rd1[i][j] is Some ==> {
        let x = last_of(log, LE::R1(i as nat, j as nat));
        &&& 0 <= x < log.len()
        &&& s.rd1[i][j] == Some(snap(c, log, x, j as nat))
        &&& full(c, s.rd1[i]) ==> x < last_of(log, LE::M1(i as nat))
    }
}

/// A second-scan slot holds the register as it was at the slot's read, which follows the mark.
pub open spec fn r2_ok(c: Cfg, s: AS, log: Seq<LE>, i: int, j: int) -> bool {
    s.rd2[i][j] is Some ==> {
        let y = last_of(log, LE::R2(i as nat, j as nat));
        &&& full(c, s.rd1[i])
        &&& last_of(log, LE::M1(i as nat)) < y < log.len()
        &&& s.rd2[i][j] == Some(snap(c, log, y, j as nat))
    }
}

/// StateMatch for a reader: its interface and istate, its scans, and, once the first scan is complete, that
/// nothing of its own follows the mark (the mark is still the candidate position of its read).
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
        &&& full(c, s.rd1[i]) ==> 0 <= last_of(log, LE::M1(i as nat)) && quiet::<Snap>(
            log,
            last_of(log, LE::M1(i as nat)),
            i as nat,
        )
    }
}

/// The invariant: StateMatch (the clauses above) and LogRefines (the explanation is a valid L execution).
pub open spec fn inv(c: Cfg, s: AS, log: Seq<LE>) -> bool {
    let ex = explain::<Snap>(log);
    let p = replay::<Snap>(c, log);
    let ls = l_run(c, ex);
    &&& a_wf(c, s)
    &&& p_wf(c, p)
    &&& ls.rst.len() == c.nr
    &&& l_valid(c, ex)
    &&& forall|j: int| 0 <= j < c.nw ==> #[trigger] writer_ok(c, s, p, log, j)
    &&& forall|i: int| 0 <= i < c.nr ==> #[trigger] reader_ok(c, s, p, ls.rst, log, i)
}

// ================================================================================================
// §4 Instance lemmas
// ================================================================================================

pub proof fn lemma_replay_wf(c: Cfg, log: Seq<LE>)
    ensures
        p_wf(c, replay::<Snap>(c, log)),
{
    lemma_bridge(c, dex::<Snap>(log));
    lemma_run_len(c, dex::<Snap>(log));
}

/// Between two positions with the same write count of register j, the register's value does not change.
pub proof fn lemma_same_cnt_same_val(c: Cfg, log: Seq<LE>, a: int, b: int, j: nat)
    requires
        0 <= a <= b <= log.len(),
        count(log.take(a), LE::DW(j)) == count(log.take(b), LE::DW(j)),
    ensures
        replay::<Snap>(c, log.take(a)).mem[j as int] == replay::<Snap>(c, log.take(b)).mem[j as int],
    decreases b - a,
{
    if a < b {
        lemma_take_step(log, b);
        lemma_count_mono(log, a, b - 1, LE::DW(j));
        assert(log[b - 1] != LE::DW(j));
        lemma_same_cnt_same_val(c, log, a, b - 1, j);
        let e = log[b - 1];
        let prev = log.take(b - 1);
        lemma_replay_push::<Snap>(c, prev, e);
        let x = run::<Snap>(c, dex::<Snap>(prev));
        assert(proj(x) == replay::<Snap>(c, prev));
        match e {
            LE::DW(r) => {
                assert(r != j);
                assert(replay::<Snap>(c, log.take(b)) == proj(l_apply(c, x, LL::DoWr(r))));
            },
            _ => {},
        }
    }
}

pub proof fn lemma_proj_full(c: Cfg, log: Seq<LE>)
    ensures
        proj(l_run(c, explain::<Snap>(log))) == replay::<Snap>(c, log),
        l_run(c, explain::<Snap>(log)).rst.len() == c.nr,
{
    lemma_projection::<Snap>(c, log, log.len() as int);
    lemma_bridge(c, explain::<Snap>(log));
    assert(log.take(log.len() as int) =~= log);
    lemma_run_len(c, explain::<Snap>(log));
}

pub proof fn lemma_run_len(c: Cfg, ls: Seq<LL>)
    ensures
        l_run(c, ls).rst.len() == c.nr,
        l_run(c, ls).rif.len() == c.nr,
        l_run(c, ls).mem.len() == c.nw,
        l_run(c, ls).wif.len() == c.nw,
        l_run(c, ls).wst.len() == c.nw,
    decreases ls.len(),
{
    if ls.len() > 0 {
        lemma_run_len(c, ls.drop_last());
    }
}

/// The double collect: equal scans read the memory as it was at the mark.
pub proof fn lemma_double_collect(c: Cfg, s: AS, log: Seq<LE>, i: int)
    requires
        inv(c, s, log),
        0 <= i < c.nr,
        s.rif[i] is Reading,
        full(c, s.rd1[i]),
        full(c, s.rd2[i]),
        s.rd1[i] == s.rd2[i],
    ensures
        replay::<Snap>(c, log.take(last_of(log, LE::M1(i as nat)))).mem == vals(c, s.rd1[i]),
{
    let p = replay::<Snap>(c, log);
    let ls = l_run(c, explain::<Snap>(log));
    let k = last_of(log, LE::M1(i as nat));
    assert(reader_ok(c, s, p, ls.rst, log, i));
    lemma_last_of_bounds(log, LE::M1(i as nat));
    let pk = replay::<Snap>(c, log.take(k));
    lemma_replay_wf(c, log.take(k));
    assert forall|j: int| 0 <= j < c.nw implies pk.mem[j] == #[trigger] vals(c, s.rd1[i])[j] by {
        assert(r1_ok(c, s, log, i, j));
        assert(r2_ok(c, s, log, i, j));
        assert(s.rd1[i][j] is Some);
        let x = last_of(log, LE::R1(i as nat, j as nat));
        let y = last_of(log, LE::R2(i as nat, j as nat));
        assert(snap(c, log, x, j as nat) == snap(c, log, y, j as nat));
        lemma_count_mono(log, x, k, LE::DW(j as nat));
        lemma_count_mono(log, k, y, LE::DW(j as nat));
        lemma_same_cnt_same_val(c, log, x, k, j as nat);
    }
    assert(pk.mem =~= vals(c, s.rd1[i]));
}

pub open spec fn touches_r(e: LE, i: nat) -> bool {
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

pub open spec fn touches_w(e: LE, j: nat) -> bool {
    match e {
        LE::BW(r, v) => r == j,
        LE::DW(r) => r == j,
        LE::EW(r) => r == j,
        _ => false,
    }
}

/// A reader the appended entry is not about keeps its clauses.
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
        !touches_r(e, i as nat),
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
            assert forall|x: int| k < x < log2.len() implies !touches::<Snap>(#[trigger] log2[x], i as nat) by {
                if x < log.len() {
                    assert(log2[x] == log[x]);
                } else {
                    assert(log2[x] == e);
                }
            }
        }
    }
}

/// A writer the appended entry is not about keeps its clauses.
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
        !touches_w(e, j as nat),
    ensures
        writer_ok(c, s2, p2, log.push(e), j),
{
    lemma_count_push(log, e, LE::DW(j as nat));
}

// ================================================================================================
// §5 The induction
// ================================================================================================

pub proof fn lemma_init(c: Cfg)
    requires
        c.nw > 0,
    ensures
        inv(c, a_init(c), Seq::empty()),
{
    let log = Seq::<LE>::empty();
    let s = a_init(c);
    lemma_proj_full(c, log);
    let ls = l_run(c, explain::<Snap>(log));
    assert(explain::<Snap>(log) == Seq::<LL>::empty());
    assert forall|j: int| 0 <= j < c.nw implies #[trigger] writer_ok(c, s, replay::<Snap>(c, log), log, j) by {}
    assert forall|i: int| 0 <= i < c.nr implies #[trigger] reader_ok(c, s, replay::<Snap>(c, log), ls.rst, log, i) by {}
}

/// A step whose entry is direct and ends no read: the explanation grows by that step.
pub proof fn lemma_push_direct(c: Cfg, log: Seq<LE>, e: LE, l: LL)
    requires
        Snap::direct(e) == Some(l),
        Snap::is_end(e) is None,
        l_valid(c, explain::<Snap>(log)),
        l_enabled(c, l_run(c, explain::<Snap>(log)), l),
    ensures
        explain::<Snap>(log.push(e)) == explain::<Snap>(log).push(l),
        l_valid(c, explain::<Snap>(log.push(e))),
        l_run(c, explain::<Snap>(log.push(e))) == l_apply(c, l_run(c, explain::<Snap>(log)), l),
        replay::<Snap>(c, log.push(e)) == proj(l_apply(c, run::<Snap>(c, dex::<Snap>(log)), l)),
        proj(run::<Snap>(c, dex::<Snap>(log))) == replay::<Snap>(c, log),
{
    lemma_push_neutral::<Snap>(log, e);
    lemma_l_push(c, explain::<Snap>(log), l);
    lemma_replay_push::<Snap>(c, log, e);
}

/// A step whose entry is silent and ends no read: the explanation is unchanged.
pub proof fn lemma_push_silent(c: Cfg, log: Seq<LE>, e: LE)
    requires
        Snap::direct(e) is None,
        Snap::is_end(e) is None,
    ensures
        explain::<Snap>(log.push(e)) == explain::<Snap>(log),
        replay::<Snap>(c, log.push(e)) == replay::<Snap>(c, log),
{
    lemma_push_neutral::<Snap>(log, e);
    lemma_replay_push::<Snap>(c, log, e);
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
    let p = replay::<Snap>(c, log);
    let ls = l_run(c, explain::<Snap>(log));
    lemma_proj_full(c, log);
    let lbl = Snap::direct(e)->Some_0;
    let jj: int = match l {
        AL::BeginWr(j, v) => j as int,
        AL::DoWr(j) => j as int,
        AL::EndWr(j) => j as int,
        _ => 0,
    };
    assert(writer_ok(c, s, p, log, jj));
    assert(l_enabled(c, ls, lbl));
    lemma_push_direct(c, log, e, lbl);
    let x = run::<Snap>(c, dex::<Snap>(log));
    assert(proj(x) == p);
    assert(replay::<Snap>(c, log2) == proj(l_apply(c, x, lbl)));
    lemma_proj_full(c, log2);
    lemma_replay_wf(c, log2);
    let p2 = replay::<Snap>(c, log2);
    let ls2 = l_run(c, explain::<Snap>(log2));
    assert forall|j: int| 0 <= j < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, j) by {
        assert(writer_ok(c, s, p, log, j));
        lemma_count_push(log, e, LE::DW(j as nat));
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
    let p = replay::<Snap>(c, log);
    let ls = l_run(c, explain::<Snap>(log));
    lemma_proj_full(c, log);
    assert(reader_ok(c, s, p, ls.rst, log, i as int));
    lemma_push_direct(c, log, e, LL::BeginRd(i));
    let x = run::<Snap>(c, dex::<Snap>(log));
    assert(proj(x) == p);
    assert(replay::<Snap>(c, log2) == proj(l_apply(c, x, LL::BeginRd(i))));
    lemma_proj_full(c, log2);
    lemma_replay_wf(c, log2);
    let p2 = replay::<Snap>(c, log2);
    let ls2 = l_run(c, explain::<Snap>(log2));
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
    let p = replay::<Snap>(c, log);
    let ls = l_run(c, explain::<Snap>(log));
    lemma_proj_full(c, log);
    lemma_push_silent(c, log, e);
    let ii = i as int;
    assert(reader_ok(c, s, p, ls.rst, log, ii));
    assert(writer_ok(c, s, p, log, j as int));
    lemma_last_of_push(log, e, e);
    assert(log1.take(log.len() as int) =~= log);
    assert(snap(c, log1, log.len() as int, j) == s.imem[j as int]);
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
        lemma_push_silent(c, log1, e2);
        lemma_proj_full(c, log2);
        lemma_replay_wf(c, log2);
        let p2 = replay::<Snap>(c, log2);
        let ls2 = l_run(c, explain::<Snap>(log2));
        assert(p2 == p);
        assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, w) by {
            assert(writer_ok(c, s, p, log, w));
            lemma_count_push(log, e, LE::DW(w as nat));
            lemma_count_push(log1, e2, LE::DW(w as nat));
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
                assert forall|x: int| last_of(log2, e2) < x < log2.len() implies !touches::<Snap>(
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
        let p2 = replay::<Snap>(c, log2);
        let ls2 = l_run(c, explain::<Snap>(log2));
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
    let p = replay::<Snap>(c, log);
    let ls = l_run(c, explain::<Snap>(log));
    lemma_proj_full(c, log);
    lemma_push_silent(c, log, e);
    lemma_proj_full(c, log2);
    lemma_replay_wf(c, log2);
    let p2 = replay::<Snap>(c, log2);
    let ls2 = l_run(c, explain::<Snap>(log2));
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
            assert forall|x: int| k < x < log2.len() implies !touches::<Snap>(#[trigger] log2[x], i) by {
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
    let p = replay::<Snap>(c, log);
    let ls = l_run(c, explain::<Snap>(log));
    lemma_proj_full(c, log);
    lemma_push_silent(c, log, e);
    lemma_proj_full(c, log2);
    lemma_replay_wf(c, log2);
    let p2 = replay::<Snap>(c, log2);
    let ls2 = l_run(c, explain::<Snap>(log2));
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

/// The end of a read: R7 places its DoRd at the mark. The two obligations are the double collect (the read is
/// valid there) and `quiet` (nothing of the reader's follows the mark); the library does the rest.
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
    let p = replay::<Snap>(c, log);
    let ex = explain::<Snap>(log);
    let ls = l_run(c, ex);
    lemma_proj_full(c, log);
    assert(reader_ok(c, s, p, ls.rst, log, ii));
    let k = last_of(log, LE::M1(i));
    lemma_last_of_bounds(log, LE::M1(i));
    // the library: the explanation splits at the mark, and the end makes the mark the DoRd
    lemma_push_end::<Snap>(log, e, i, k);
    let pre = ex_range::<Snap>(log, 0, k);
    let post = ex_range::<Snap>(log, k + 1, log.len() as int);
    let d = LL::DoRd(i);
    let mid = pre.push(d) + post;
    assert(explain::<Snap>(log2) == mid.push(LL::EndRd(i, m)));
    // obligation 1: the read is valid at the mark (the double collect)
    lemma_bridge(c, pre + post);
    lemma_bridge(c, pre);
    lemma_part_stable::<Snap>(c, pre, post, i);
    assert(ex == pre + post);
    lemma_run_len(c, pre);
    assert(l_run(c, pre).rif[ii] is Reading && l_run(c, pre).rst[ii] is Cmd);
    assert(l_enabled(c, l_run(c, pre), d));
    lemma_projection::<Snap>(c, log, k);
    lemma_double_collect(c, s, log, ii);
    assert(l_run(c, pre).mem == m);
    // obligation 2 was `quiet`, consumed by lemma_push_end; the library inserts the DoRd
    lemma_insert::<Snap>(c, pre, post, i);
    lemma_bridge(c, mid);
    let ls1 = l_run(c, mid);
    assert(ls1.rst[ii] == RSt::Out(m)) by {
        assert(Snap::part(ls1, i) == Snap::part(l_apply(c, l_run(c, pre), d), i));
    }
    assert(ls1.rif[ii] is Reading);
    lemma_run_len(c, mid);
    lemma_run_len(c, ex);
    lemma_rest_fields(ls1, ls, i);
    lemma_l_push(c, mid, LL::EndRd(i, m));
    let ls2 = l_run(c, explain::<Snap>(log2));
    lemma_replay_push::<Snap>(c, log, e);
    let x = run::<Snap>(c, dex::<Snap>(log));
    assert(proj(x) == p);
    assert(replay::<Snap>(c, log2) == proj(l_apply(c, x, LL::EndRd(i, m))));
    lemma_proj_full(c, log2);
    lemma_replay_wf(c, log2);
    let p2 = replay::<Snap>(c, log2);
    assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_ok(c, s2, p2, log2, w) by {
        assert(writer_ok(c, s, p, log, w));
        lemma_writer_frame(c, s, s2, p, p2, log, e, w);
    }
    assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_ok(c, s2, p2, ls2.rst, log2, r) by {
        assert(reader_ok(c, s, p, ls.rst, log, r));
        if r != ii {
            assert(ls2.rst[r] == ls.rst[r]);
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

/// The library's theorem, in the model's terms: the trait's steps are the model's, so its runs are the model's.
pub proof fn lemma_code_bridge(c: Cfg, als: Seq<AL>)
    ensures
        crate::r7::a_run::<Snap>(c, als) == crate::model::a_run(c, als),
        crate::r7::a_valid::<Snap>(c, als) == crate::model::a_valid(c, als),
        crate::r7::a_trace::<Snap>(als) == crate::model::a_trace(als),
    decreases als.len(),
{
    if als.len() > 0 {
        lemma_code_bridge(c, als.drop_last());
    }
}

pub proof fn theorem_r7(c: Cfg, als: Seq<AL>) -> (lls: Seq<LL>)
    requires
        c.nw > 0,
        crate::model::a_valid(c, als),
    ensures
        l_valid(c, lls),
        l_trace(lls) == crate::model::a_trace(als),
{
    lemma_code_bridge(c, als);
    let lls = theorem::<Snap>(c, als);
    lemma_bridge(c, lls);
    lls
}

} // verus!
