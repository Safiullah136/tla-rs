//! The auxiliary-variable proof, following Lamport and Merz (arXiv 1703.05121) Section 6.5-6.6:
//!
//! 1. `A` plus a history variable refines `NL` (NewLinearSnapshot, their Figure 21): a reader's `rstate` holds
//!    every memory value seen since its read began, and `EndRd` returns any of them. Their history variable `h`
//!    mirrors `rstate`. For a deductive proof it is not enough: the double-collect argument needs the registers'
//!    write counts at every snapshot and the position of the snapshot at which the first scan completed. So the
//!    history here is `hist` (snapshots of `imem`, pairs) and `m1` (that position). Section 1.
//! 2. `NL` plus a prophecy variable `p` refines `L`: `p[i]` predicts which element of `rstate[i]` the read will
//!    return. Their stuttering variable `s` is not needed in Verus: a forward simulation here maps one step to a
//!    sequence of spec steps. Section 2.
//! 3. Prophecy soundness: every `NL` execution is an `NLP` execution for the prophecy read off its future.
//!    Section 3. This is where "predicting the future" is paid for: the prophecy is constructed from the whole
//!    label sequence by looking ahead.
//! 4. Composition: an `A` execution gives an `NL` execution with the same visible events (1), which gives an
//!    `NLP` execution (3), which gives an `L` execution with the same visible events (2). Section 4.
use vstd::prelude::*;
use crate::model::*;

verus! {

// ================================================================================================
// NL: NewLinearSnapshot
// ================================================================================================

pub struct NS {
    pub mem: Mem,
    pub rif: Seq<RIf>,
    pub rstate: Seq<Seq<Mem>>,
    pub wif: Seq<WIf>,
    pub wst: Seq<WSt>,
}

pub enum NLL {
    BeginRd(nat),
    EndRd(nat, nat),  // reader, index into rstate
    BeginWr(nat, int),
    DoWr(nat),
    EndWr(nat),
}

pub open spec fn n_init(c: Cfg) -> NS {
    NS {
        mem: init_mem(c),
        rif: Seq::new(c.nr, |i: int| RIf::Idle(init_mem(c))),
        rstate: Seq::new(c.nr, |i: int| Seq::<Mem>::empty()),
        wif: Seq::new(c.nw, |j: int| WIf::Idle),
        wst: Seq::new(c.nw, |j: int| WSt::Out),
    }
}

pub open spec fn n_enabled(c: Cfg, s: NS, l: NLL) -> bool {
    match l {
        NLL::BeginRd(i) => i < c.nr && s.rif[i as int] is Idle,
        NLL::EndRd(i, k) => i < c.nr && s.rif[i as int] is Reading && k < s.rstate[i as int].len(),
        NLL::BeginWr(j, v) => j < c.nw && s.wif[j as int] is Idle,
        NLL::DoWr(j) => j < c.nw && s.wif[j as int] is Writing && s.wst[j as int] is Cmd,
        NLL::EndWr(j) => j < c.nw && s.wif[j as int] is Writing && s.wst[j as int] is Out,
    }
}

pub open spec fn append_active(rs: Seq<Seq<Mem>>, m: Mem) -> Seq<Seq<Mem>> {
    Seq::new(rs.len(), |i: int| if rs[i].len() == 0 { rs[i] } else { rs[i].push(m) })
}

pub open spec fn n_apply(c: Cfg, s: NS, l: NLL) -> NS {
    match l {
        NLL::BeginRd(i) => NS {
            rif: s.rif.update(i as int, RIf::Reading),
            rstate: s.rstate.update(i as int, seq![s.mem]),
            ..s
        },
        NLL::EndRd(i, k) => NS {
            rif: s.rif.update(i as int, RIf::Idle(s.rstate[i as int][k as int])),
            rstate: s.rstate.update(i as int, Seq::empty()),
            ..s
        },
        NLL::BeginWr(j, v) => NS {
            wif: s.wif.update(j as int, WIf::Writing(v)),
            wst: s.wst.update(j as int, WSt::Cmd(v)),
            ..s
        },
        NLL::DoWr(j) => {
            let mem2 = s.mem.update(j as int, s.wst[j as int]->Cmd_0);
            NS { mem: mem2, wst: s.wst.update(j as int, WSt::Out), rstate: append_active(s.rstate, mem2), ..s }
        },
        NLL::EndWr(j) => NS { wif: s.wif.update(j as int, WIf::Idle), ..s },
    }
}

pub open spec fn n_run(c: Cfg, ls: Seq<NLL>) -> NS
    decreases ls.len(),
{
    if ls.len() == 0 { n_init(c) } else { n_apply(c, n_run(c, ls.drop_last()), ls.last()) }
}

pub open spec fn n_valid(c: Cfg, ls: Seq<NLL>) -> bool
    decreases ls.len(),
{
    if ls.len() == 0 {
        true
    } else {
        n_valid(c, ls.drop_last()) && n_enabled(c, n_run(c, ls.drop_last()), ls.last())
    }
}

pub open spec fn n_vis(c: Cfg, s: NS, l: NLL) -> Seq<Ev> {
    match l {
        NLL::BeginRd(i) => seq![Ev::BeginRd(i)],
        NLL::EndRd(i, k) => seq![Ev::EndRd(i, s.rstate[i as int][k as int])],
        NLL::BeginWr(j, v) => seq![Ev::BeginWr(j, v)],
        NLL::EndWr(j) => seq![Ev::EndWr(j)],
        _ => Seq::empty(),
    }
}

pub open spec fn n_trace(c: Cfg, ls: Seq<NLL>) -> Seq<Ev>
    decreases ls.len(),
{
    if ls.len() == 0 {
        Seq::empty()
    } else {
        n_trace(c, ls.drop_last()) + n_vis(c, n_run(c, ls.drop_last()), ls.last())
    }
}

pub proof fn lemma_n_push(c: Cfg, ls: Seq<NLL>, l: NLL)
    ensures
        n_run(c, ls.push(l)) == n_apply(c, n_run(c, ls), l),
        n_valid(c, ls.push(l)) == (n_valid(c, ls) && n_enabled(c, n_run(c, ls), l)),
        n_trace(c, ls.push(l)) == n_trace(c, ls) + n_vis(c, n_run(c, ls), l),
{
    assert(ls.push(l).drop_last() =~= ls);
}

pub proof fn lemma_n_wf(c: Cfg, ls: Seq<NLL>)
    ensures
        n_run(c, ls).mem.len() == c.nw,
        n_run(c, ls).rif.len() == c.nr,
        n_run(c, ls).rstate.len() == c.nr,
        n_run(c, ls).wif.len() == c.nw,
        n_run(c, ls).wst.len() == c.nw,
    decreases ls.len(),
{
    if ls.len() > 0 {
        lemma_n_wf(c, ls.drop_last());
    }
}

// ================================================================================================
// Section 1: A with a history variable refines NL
// ================================================================================================

/// The history variable: per reader, the snapshots of `imem` since its read began (empty when idle), and the
/// position in that sequence of the snapshot at which its first scan completed (-1 before that).
pub struct Hist {
    pub hist: Seq<Seq<Seq<Pair>>>,
    pub m1: Seq<int>,
}

pub open spec fn h_init(c: Cfg) -> Hist {
    Hist { hist: Seq::new(c.nr, |i: int| Seq::<Seq<Pair>>::empty()), m1: Seq::new(c.nr, |i: int| -1int) }
}

pub open spec fn append_active_h(hs: Seq<Seq<Seq<Pair>>>, im: Seq<Pair>) -> Seq<Seq<Seq<Pair>>> {
    Seq::new(hs.len(), |i: int| if hs[i].len() == 0 { hs[i] } else { hs[i].push(im) })
}

/// How the history changes with each step of A (it reads A's state, never changes it).
pub open spec fn h_apply(c: Cfg, s: AS, h: Hist, l: AL) -> Hist {
    let s2 = a_apply(c, s, l);
    match l {
        AL::BeginRd(i) => Hist { hist: h.hist.update(i as int, seq![s.imem]), m1: h.m1.update(i as int, -1) },
        AL::DoWr(j) => Hist { hist: append_active_h(h.hist, s2.imem), ..h },
        AL::Rd1(i, j) => if full(c, s2.rd1[i as int]) {
            Hist { m1: h.m1.update(i as int, h.hist[i as int].len() - 1), ..h }
        } else {
            h
        },
        AL::EndRd(i, m) => Hist {
            hist: h.hist.update(i as int, Seq::empty()),
            m1: h.m1.update(i as int, -1),
        },
        AL::Retry(i) => Hist { m1: h.m1.update(i as int, -1), ..h },
        _ => h,
    }
}

pub open spec fn h_run(c: Cfg, als: Seq<AL>) -> Hist
    decreases als.len(),
{
    if als.len() == 0 {
        h_init(c)
    } else {
        h_apply(c, a_run(c, als.drop_last()), h_run(c, als.drop_last()), als.last())
    }
}

pub proof fn lemma_h_push(c: Cfg, als: Seq<AL>, l: AL)
    ensures
        h_run(c, als.push(l)) == h_apply(c, a_run(c, als), h_run(c, als), l),
{
    assert(als.push(l).drop_last() =~= als);
}

pub open spec fn vals_of(im: Seq<Pair>) -> Mem {
    im.map_values(|p: Pair| p.0)
}

/// The refinement mapping from A with its history to NL.
pub open spec fn n_bar(c: Cfg, s: AS, h: Hist) -> NS {
    NS {
        mem: vals_of(s.imem),
        rif: s.rif,
        rstate: Seq::new(c.nr, |i: int| h.hist[i].map_values(|im: Seq<Pair>| vals_of(im))),
        wif: s.wif,
        wst: Seq::new(c.nw, |j: int| wst_bar(s, j)),
    }
}

pub open spec fn wst_bar(s: AS, j: int) -> WSt {
    if s.wif[j] is Writing && s.wrnum[j] != s.imem[j].1 { WSt::Cmd(s.wif[j]->Writing_0) } else { WSt::Out }
}

/// `p` was read no later than `q` from the same register: fewer writes, or the same pair.
pub open spec fn before(p: Pair, q: Pair) -> bool {
    p.1 < q.1 || p == q
}

pub open spec fn ah_wf(c: Cfg, s: AS, h: Hist) -> bool {
    &&& c.nw > 0
    &&& s.imem.len() == c.nw
    &&& s.wrnum.len() == c.nw
    &&& s.wif.len() == c.nw
    &&& s.rif.len() == c.nr
    &&& s.rd1.len() == c.nr
    &&& s.rd2.len() == c.nr
    &&& h.hist.len() == c.nr
    &&& h.m1.len() == c.nr
    &&& forall|i: int| 0 <= i < c.nr ==> (#[trigger] s.rd1[i]).len() == c.nw
    &&& forall|i: int| 0 <= i < c.nr ==> (#[trigger] s.rd2[i]).len() == c.nw
}

pub open spec fn writer_inv(s: AS, j: int) -> bool {
    &&& s.wif[j] is Idle ==> s.wrnum[j] == s.imem[j].1
    &&& s.wif[j] is Writing ==> (s.wrnum[j] == s.imem[j].1 + 1 || s.wrnum[j] == s.imem[j].1)
}

/// The mark snapshot: the one the first scan completed at.
pub open spec fn mark(s: AS, h: Hist, i: int) -> Seq<Pair> {
    h.hist[i][h.m1[i]]
}

pub open spec fn reader_inv(c: Cfg, s: AS, h: Hist, i: int) -> bool {
    &&& s.rif[i] is Idle ==> h.hist[i].len() == 0 && s.rd1[i] == empty_scan(c) && s.rd2[i] == empty_scan(c)
    &&& s.rif[i] is Reading ==> {
        &&& h.hist[i].len() > 0
        &&& h.hist[i].last() == s.imem
        &&& forall|k: int| 0 <= k < h.hist[i].len() ==> (#[trigger] h.hist[i][k]).len() == c.nw
        &&& -1 <= h.m1[i] < h.hist[i].len()
        &&& (h.m1[i] >= 0) == full(c, s.rd1[i])
        &&& h.m1[i] >= 0 ==> forall|j: int| 0 <= j < c.nw ==> before(#[trigger] mark(s, h, i)[j], s.imem[j])
        &&& forall|j: int| 0 <= j < c.nw ==> #[trigger] rd1_inv(c, s, h, i, j)
        &&& forall|j: int| 0 <= j < c.nw ==> #[trigger] rd2_inv(c, s, h, i, j)
    }
}

pub open spec fn rd1_inv(c: Cfg, s: AS, h: Hist, i: int, j: int) -> bool {
    s.rd1[i][j] is Some ==> before(s.rd1[i][j]->Some_0, if h.m1[i] >= 0 { mark(s, h, i)[j] } else { s.imem[j] })
}

pub open spec fn rd2_inv(c: Cfg, s: AS, h: Hist, i: int, j: int) -> bool {
    s.rd2[i][j] is Some ==> h.m1[i] >= 0 && before(mark(s, h, i)[j], s.rd2[i][j]->Some_0)
}

pub open spec fn inv_h(c: Cfg, s: AS, h: Hist) -> bool {
    &&& ah_wf(c, s, h)
    &&& forall|j: int| 0 <= j < c.nw ==> #[trigger] writer_inv(s, j)
    &&& forall|i: int| 0 <= i < c.nr ==> #[trigger] reader_inv(c, s, h, i)
}

pub proof fn lemma_h_init(c: Cfg)
    requires
        c.nw > 0,
    ensures
        inv_h(c, a_init(c), h_init(c)),
        n_bar(c, a_init(c), h_init(c)) == n_init(c),
{
    let s = a_init(c);
    let h = h_init(c);
    assert forall|j: int| 0 <= j < c.nw implies #[trigger] writer_inv(s, j) by {}
    assert forall|i: int| 0 <= i < c.nr implies #[trigger] reader_inv(c, s, h, i) by {}
    assert(vals_of(s.imem) =~= init_mem(c));
    assert forall|i: int| 0 <= i < c.nr implies n_bar(c, s, h).rstate[i] == #[trigger] n_init(c).rstate[i] by {
        assert(h.hist[i] == Seq::<Seq<Pair>>::empty());
        assert(Seq::<Seq<Pair>>::empty().map_values(|im: Seq<Pair>| vals_of(im)) =~= Seq::<Mem>::empty());
    }
    assert(n_bar(c, s, h).rstate =~= n_init(c).rstate);
    assert(n_bar(c, s, h).wst =~= n_init(c).wst);
}

/// The steps of NL that a step of A corresponds to (at most one).
pub open spec fn n_steps(c: Cfg, s: AS, h: Hist, l: AL) -> Seq<NLL> {
    match l {
        AL::BeginWr(j, v) => seq![NLL::BeginWr(j, v)],
        AL::DoWr(j) => seq![NLL::DoWr(j)],
        AL::EndWr(j) => seq![NLL::EndWr(j)],
        AL::BeginRd(i) => seq![NLL::BeginRd(i)],
        AL::EndRd(i, m) => seq![NLL::EndRd(i, h.m1[i as int] as nat)],
        _ => Seq::empty(),
    }
}

pub open spec fn n_apply_seq(c: Cfg, s: NS, ls: Seq<NLL>) -> NS
    decreases ls.len(),
{
    if ls.len() == 0 { s } else { n_apply(c, n_apply_seq(c, s, ls.drop_last()), ls.last()) }
}

pub open spec fn n_enabled_seq(c: Cfg, s: NS, ls: Seq<NLL>) -> bool
    decreases ls.len(),
{
    if ls.len() == 0 {
        true
    } else {
        n_enabled_seq(c, s, ls.drop_last()) && n_enabled(c, n_apply_seq(c, s, ls.drop_last()), ls.last())
    }
}

pub open spec fn n_vis_seq(c: Cfg, s: NS, ls: Seq<NLL>) -> Seq<Ev>
    decreases ls.len(),
{
    if ls.len() == 0 {
        Seq::empty()
    } else {
        n_vis_seq(c, s, ls.drop_last()) + n_vis(c, n_apply_seq(c, s, ls.drop_last()), ls.last())
    }
}

pub proof fn lemma_n_seq_one(c: Cfg, s: NS, l: NLL)
    ensures
        n_apply_seq(c, s, seq![l]) == n_apply(c, s, l),
        n_enabled_seq(c, s, seq![l]) == n_enabled(c, s, l),
        n_vis_seq(c, s, seq![l]) == n_vis(c, s, l),
{
    let e = Seq::<NLL>::empty();
    assert(seq![l].drop_last() =~= e);
    assert(seq![l].last() == l);
    assert(n_apply_seq(c, s, e) == s);
    assert(n_enabled_seq(c, s, e));
    assert(n_vis_seq(c, s, e) == Seq::<Ev>::empty());
    assert(Seq::<Ev>::empty() + n_vis(c, s, l) =~= n_vis(c, s, l));
}

pub proof fn lemma_n_seq_concat(c: Cfg, s: NS, a: Seq<NLL>, b: Seq<NLL>)
    ensures
        n_apply_seq(c, s, a + b) == n_apply_seq(c, n_apply_seq(c, s, a), b),
        n_enabled_seq(c, s, a + b) == (n_enabled_seq(c, s, a) && n_enabled_seq(c, n_apply_seq(c, s, a), b)),
        n_vis_seq(c, s, a + b) == n_vis_seq(c, s, a) + n_vis_seq(c, n_apply_seq(c, s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(n_vis_seq(c, s, a) + Seq::<Ev>::empty() =~= n_vis_seq(c, s, a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_n_seq_concat(c, s, a, b.drop_last());
        assert(n_vis_seq(c, s, a) + n_vis_seq(c, n_apply_seq(c, s, a), b.drop_last()) + n_vis(
            c,
            n_apply_seq(c, s, a + b.drop_last()),
            b.last(),
        ) =~= n_vis_seq(c, s, a) + (n_vis_seq(c, n_apply_seq(c, s, a), b.drop_last()) + n_vis(
            c,
            n_apply_seq(c, s, a + b.drop_last()),
            b.last(),
        )));
    }
}

/// The double collect, on the history: the scans agree, so the first scan read the mark snapshot.
pub proof fn lemma_h_double_collect(c: Cfg, s: AS, h: Hist, i: int)
    requires
        inv_h(c, s, h),
        0 <= i < c.nr,
        s.rif[i] is Reading,
        full(c, s.rd1[i]),
        full(c, s.rd2[i]),
        s.rd1[i] == s.rd2[i],
    ensures
        h.m1[i] >= 0,
        vals_of(mark(s, h, i)) == vals(c, s.rd1[i]),
{
    assert(reader_inv(c, s, h, i));
    assert forall|j: int| 0 <= j < c.nw implies vals_of(mark(s, h, i))[j] == #[trigger] vals(c, s.rd1[i])[j] by {
        assert(rd1_inv(c, s, h, i, j));
        assert(rd2_inv(c, s, h, i, j));
        assert(s.rd1[i][j] is Some);
        let p = s.rd1[i][j]->Some_0;
        let q = s.rd2[i][j]->Some_0;
        let mk = mark(s, h, i)[j];
        assert(p == q);
        assert(before(p, mk) && before(mk, q));
        assert(mk == p);
    }
    assert(vals_of(mark(s, h, i)) =~= vals(c, s.rd1[i]));
}

/// A reader nothing happened to keeps its invariant (the memory did not change either).
pub proof fn lemma_reader_same(c: Cfg, s: AS, s2: AS, h: Hist, h2: Hist, r: int)
    requires
        0 <= r < c.nr,
        ah_wf(c, s, h),
        reader_inv(c, s, h, r),
        s2.imem == s.imem,
        s2.rif[r] == s.rif[r],
        s2.rd1[r] == s.rd1[r],
        s2.rd2[r] == s.rd2[r],
        h2.hist[r] == h.hist[r],
        h2.m1[r] == h.m1[r],
    ensures
        reader_inv(c, s2, h2, r),
{
    if s.rif[r] is Reading {
        if h.m1[r] >= 0 {
            assert(mark(s2, h2, r) == mark(s, h, r));
        }
        assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd1_inv(c, s2, h2, r, w) by {
            assert(rd1_inv(c, s, h, r, w));
        }
        assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd2_inv(c, s2, h2, r, w) by {
            assert(rd2_inv(c, s, h, r, w));
        }
    }
}

/// A reader keeps its invariant across a write: every register moves forward (`before`), and if the reader is
/// reading, its history gains the new memory.
pub proof fn lemma_reader_dowr(c: Cfg, s: AS, s2: AS, h: Hist, h2: Hist, r: int)
    requires
        0 <= r < c.nr,
        ah_wf(c, s, h),
        reader_inv(c, s, h, r),
        s2.imem.len() == c.nw,
        forall|w: int| 0 <= w < c.nw ==> before(#[trigger] s.imem[w], s2.imem[w]),
        s2.rif[r] == s.rif[r],
        s2.rd1[r] == s.rd1[r],
        s2.rd2[r] == s.rd2[r],
        h2.hist[r] == (if h.hist[r].len() == 0 { h.hist[r] } else { h.hist[r].push(s2.imem) }),
        h2.m1[r] == h.m1[r],
    ensures
        reader_inv(c, s2, h2, r),
{
    if s.rif[r] is Reading {
        assert(h2.hist[r] == h.hist[r].push(s2.imem));
        assert(h2.hist[r].last() == s2.imem);
        assert forall|k: int| 0 <= k < h2.hist[r].len() implies (#[trigger] h2.hist[r][k]).len() == c.nw by {
            if k < h.hist[r].len() {
                assert(h2.hist[r][k] == h.hist[r][k]);
            }
        }
        if h.m1[r] >= 0 {
            assert(mark(s2, h2, r) == mark(s, h, r));
            assert forall|w: int| 0 <= w < c.nw implies before(#[trigger] mark(s2, h2, r)[w], s2.imem[w]) by {
                assert(before(mark(s, h, r)[w], s.imem[w]));
                assert(before(s.imem[w], s2.imem[w]));
            }
        }
        assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd1_inv(c, s2, h2, r, w) by {
            assert(rd1_inv(c, s, h, r, w));
            assert(before(s.imem[w], s2.imem[w]));
            if h.m1[r] >= 0 {
                assert(mark(s2, h2, r) == mark(s, h, r));
            }
        }
        assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd2_inv(c, s2, h2, r, w) by {
            assert(rd2_inv(c, s, h, r, w));
            if h.m1[r] >= 0 {
                assert(mark(s2, h2, r) == mark(s, h, r));
            }
        }
    }
}

/// Every step of A keeps the invariant and simulates its NL steps under the mapping, with the same visible events.
pub proof fn lemma_h_step(c: Cfg, s: AS, h: Hist, l: AL)
    requires
        inv_h(c, s, h),
        a_enabled(c, s, l),
    ensures
        inv_h(c, a_apply(c, s, l), h_apply(c, s, h, l)),
        n_enabled_seq(c, n_bar(c, s, h), n_steps(c, s, h, l)),
        n_apply_seq(c, n_bar(c, s, h), n_steps(c, s, h, l)) == n_bar(c, a_apply(c, s, l), h_apply(c, s, h, l)),
        n_vis_seq(c, n_bar(c, s, h), n_steps(c, s, h, l)) == a_vis(l),
{
    let s2 = a_apply(c, s, l);
    let h2 = h_apply(c, s, h, l);
    let b = n_bar(c, s, h);
    let b2 = n_bar(c, s2, h2);
    match l {
        AL::BeginWr(j, v) => {
            let jj = j as int;
            lemma_n_seq_one(c, b, NLL::BeginWr(j, v));
            assert(writer_inv(s, jj));
            assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_inv(s2, w) by {
                assert(writer_inv(s, w));
            }
            assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_inv(c, s2, h2, r) by {
                assert(reader_inv(c, s, h, r));
                lemma_reader_same(c, s, s2, h, h2, r);
            }
            assert(n_apply(c, b, NLL::BeginWr(j, v)).wst =~= b2.wst);
            assert(n_apply(c, b, NLL::BeginWr(j, v)) == b2);
        },
        AL::DoWr(j) => {
            let jj = j as int;
            lemma_n_seq_one(c, b, NLL::DoWr(j));
            assert(writer_inv(s, jj));
            assert(b.wst[jj] == WSt::Cmd(s.wif[jj]->Writing_0));
            assert(s.wrnum[jj] == s.imem[jj].1 + 1);
            assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_inv(s2, w) by {
                assert(writer_inv(s, w));
            }
            assert forall|w: int| 0 <= w < c.nw implies before(#[trigger] s.imem[w], s2.imem[w]) by {
                if w != jj {
                    assert(s2.imem[w] == s.imem[w]);
                } else {
                    assert(s2.imem[w].1 == s.imem[w].1 + 1);
                }
            }
            assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_inv(c, s2, h2, r) by {
                assert(reader_inv(c, s, h, r));
                assert(h2.hist[r] == (if h.hist[r].len() == 0 { h.hist[r] } else { h.hist[r].push(s2.imem) }));
                lemma_reader_dowr(c, s, s2, h, h2, r);
            }
            let nb = n_apply(c, b, NLL::DoWr(j));
            assert(nb.mem =~= b2.mem);
            assert(nb.wst =~= b2.wst);
            assert forall|r: int| 0 <= r < c.nr implies nb.rstate[r] == #[trigger] b2.rstate[r] by {
                assert(reader_inv(c, s, h, r));
                if s.rif[r] is Reading {
                    assert(h.hist[r].len() > 0);
                    assert(b.rstate[r].len() > 0);
                    assert(h2.hist[r] == h.hist[r].push(s2.imem));
                    assert(h2.hist[r].map_values(|im: Seq<Pair>| vals_of(im)) =~= h.hist[r].map_values(
                        |im: Seq<Pair>| vals_of(im),
                    ).push(vals_of(s2.imem)));
                } else {
                    assert(h.hist[r].len() == 0);
                    assert(b.rstate[r].len() == 0);
                }
            }
            assert(nb.rstate =~= b2.rstate);
            assert(nb == b2);
        },
        AL::EndWr(j) => {
            lemma_n_seq_one(c, b, NLL::EndWr(j));
            assert(writer_inv(s, j as int));
            assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_inv(s2, w) by {
                assert(writer_inv(s, w));
            }
            assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_inv(c, s2, h2, r) by {
                assert(reader_inv(c, s, h, r));
                lemma_reader_same(c, s, s2, h, h2, r);
            }
            assert(n_apply(c, b, NLL::EndWr(j)).wst =~= b2.wst);
            assert(n_apply(c, b, NLL::EndWr(j)) == b2);
        },
        AL::BeginRd(i) => {
            let ii = i as int;
            lemma_n_seq_one(c, b, NLL::BeginRd(i));
            assert(reader_inv(c, s, h, ii));
            assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_inv(s2, w) by {
                assert(writer_inv(s, w));
            }
            assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_inv(c, s2, h2, r) by {
                assert(reader_inv(c, s, h, r));
                if r == ii {
                    assert(h2.hist[r] == seq![s.imem]);
                    assert(h2.hist[r].last() == s2.imem);
                    assert(h2.m1[r] == -1);
                    assert(!full(c, s2.rd1[r])) by {
                        assert(s2.rd1[r][0] is None);
                    }
                    assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd1_inv(c, s2, h2, r, w) by {
                        assert(s2.rd1[r][w] is None);
                    }
                    assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd2_inv(c, s2, h2, r, w) by {
                        assert(s2.rd2[r][w] is None);
                    }
                } else {
                    lemma_reader_same(c, s, s2, h, h2, r);
                }
            }
            let nb = n_apply(c, b, NLL::BeginRd(i));
            assert(nb.wst =~= b2.wst);
            assert(seq![s.imem].map_values(|im: Seq<Pair>| vals_of(im)) =~= seq![vals_of(s.imem)]);
            assert(nb.rstate =~= b2.rstate);
            assert(nb == b2);
        },
        AL::Rd1(i, j) => {
            let ii = i as int;
            let jj = j as int;
            assert(n_steps(c, s, h, l) =~= Seq::<NLL>::empty());
            assert(reader_inv(c, s, h, ii));
            assert(!full(c, s.rd1[ii]));
            assert(h.m1[ii] == -1);
            assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_inv(s2, w) by {
                assert(writer_inv(s, w));
            }
            assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_inv(c, s2, h2, r) by {
                assert(reader_inv(c, s, h, r));
                if r == ii {
                    assert(h2.hist[r] == h.hist[r]);
                    if full(c, s2.rd1[r]) {
                        assert(h2.m1[r] == h.hist[r].len() - 1);
                        assert(mark(s2, h2, r) == h.hist[r].last());
                        assert(mark(s2, h2, r) == s.imem);
                    } else {
                        assert(h2.m1[r] == -1);
                    }
                    assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd1_inv(c, s2, h2, r, w) by {
                        assert(rd1_inv(c, s, h, r, w));
                        if w == jj {
                            assert(s2.rd1[r][w] == Some(s.imem[w]));
                        }
                    }
                    assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd2_inv(c, s2, h2, r, w) by {
                        assert(rd2_inv(c, s, h, r, w));
                        assert(s2.rd2[r][w] is None);
                    }
                } else {
                    lemma_reader_same(c, s, s2, h, h2, r);
                }
            }
            assert(b2.wst =~= b.wst);
            assert(b2.rstate =~= b.rstate);
            assert(b2 == b);
        },
        AL::Rd2(i, j) => {
            let ii = i as int;
            let jj = j as int;
            assert(n_steps(c, s, h, l) =~= Seq::<NLL>::empty());
            assert(reader_inv(c, s, h, ii));
            assert(full(c, s.rd1[ii]));
            assert(h.m1[ii] >= 0);
            assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_inv(s2, w) by {
                assert(writer_inv(s, w));
            }
            assert(h2 == h);
            assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_inv(c, s2, h2, r) by {
                assert(reader_inv(c, s, h, r));
                if r == ii {
                    assert(mark(s2, h2, r) == mark(s, h, r));
                    assert(s2.rd1[r] == s.rd1[r]);
                    assert(s2.rif[r] == s.rif[r]);
                    assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd1_inv(c, s2, h2, r, w) by {
                        assert(rd1_inv(c, s, h, r, w));
                    }
                    assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd2_inv(c, s2, h2, r, w) by {
                        assert(rd2_inv(c, s, h, r, w));
                        if w == jj {
                            assert(s2.rd2[r][w] == Some(s.imem[w]));
                            assert(before(mark(s, h, r)[w], s.imem[w]));
                        } else {
                            assert(s2.rd2[r][w] == s.rd2[r][w]);
                        }
                    }
                    assert forall|w: int| 0 <= w < c.nw implies before(#[trigger] mark(s2, h2, r)[w], s2.imem[w]) by {
                        assert(before(mark(s, h, r)[w], s.imem[w]));
                    }
                } else {
                    lemma_reader_same(c, s, s2, h, h2, r);
                }
            }
            assert(b2.wst =~= b.wst);
            assert(b2.rstate =~= b.rstate);
            assert(b2 == b);
        },
        AL::Retry(i) => {
            let ii = i as int;
            assert(n_steps(c, s, h, l) =~= Seq::<NLL>::empty());
            assert(reader_inv(c, s, h, ii));
            assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_inv(s2, w) by {
                assert(writer_inv(s, w));
            }
            assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_inv(c, s2, h2, r) by {
                assert(reader_inv(c, s, h, r));
                if r == ii {
                    assert(!full(c, s2.rd1[r])) by {
                        assert(s2.rd1[r][0] is None);
                    }
                    assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd1_inv(c, s2, h2, r, w) by {
                        assert(s2.rd1[r][w] is None);
                    }
                    assert forall|w: int| 0 <= w < c.nw implies #[trigger] rd2_inv(c, s2, h2, r, w) by {
                        assert(s2.rd2[r][w] is None);
                    }
                } else {
                    lemma_reader_same(c, s, s2, h, h2, r);
                }
            }
            assert(b2.wst =~= b.wst);
            assert(b2.rstate =~= b.rstate);
            assert(b2 == b);
        },
        AL::EndRd(i, m) => {
            let ii = i as int;
            lemma_h_double_collect(c, s, h, ii);
            let k = h.m1[ii] as nat;
            let nl = NLL::EndRd(i, k);
            lemma_n_seq_one(c, b, nl);
            assert(reader_inv(c, s, h, ii));
            assert(b.rstate[ii][k as int] == vals_of(mark(s, h, ii)));
            assert(b.rstate[ii][k as int] == m);
            assert forall|w: int| 0 <= w < c.nw implies #[trigger] writer_inv(s2, w) by {
                assert(writer_inv(s, w));
            }
            assert forall|r: int| 0 <= r < c.nr implies #[trigger] reader_inv(c, s2, h2, r) by {
                assert(reader_inv(c, s, h, r));
                if r != ii {
                    lemma_reader_same(c, s, s2, h, h2, r);
                } else {
                    assert(h2.hist[r].len() == 0);
                }
            }
            let nb = n_apply(c, b, nl);
            assert(nb.wst =~= b2.wst);
            assert(Seq::<Seq<Pair>>::empty().map_values(|im: Seq<Pair>| vals_of(im)) =~= Seq::<Mem>::empty());
            assert(nb.rstate =~= b2.rstate);
            assert(nb == b2);
            assert(n_vis(c, b, nl) == seq![Ev::EndRd(i, m)]);
        },
    }
}

/// The NL label sequence an A execution maps to.
pub open spec fn n_of(c: Cfg, als: Seq<AL>) -> Seq<NLL>
    decreases als.len(),
{
    if als.len() == 0 {
        Seq::empty()
    } else {
        n_of(c, als.drop_last()) + n_steps(c, a_run(c, als.drop_last()), h_run(c, als.drop_last()), als.last())
    }
}

pub proof fn lemma_n_run_seq(c: Cfg, a: Seq<NLL>, b: Seq<NLL>)
    ensures
        n_run(c, a + b) == n_apply_seq(c, n_run(c, a), b),
        n_valid(c, a + b) == (n_valid(c, a) && n_enabled_seq(c, n_run(c, a), b)),
        n_trace(c, a + b) == n_trace(c, a) + n_vis_seq(c, n_run(c, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(n_trace(c, a) + Seq::<Ev>::empty() =~= n_trace(c, a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_n_run_seq(c, a, b.drop_last());
        assert(n_trace(c, a) + n_vis_seq(c, n_run(c, a), b.drop_last()) + n_vis(
            c,
            n_run(c, a + b.drop_last()),
            b.last(),
        ) =~= n_trace(c, a) + (n_vis_seq(c, n_run(c, a), b.drop_last()) + n_vis(
            c,
            n_run(c, a + b.drop_last()),
            b.last(),
        )));
    }
}

pub proof fn theorem_stage1(c: Cfg, als: Seq<AL>)
    requires
        c.nw > 0,
        a_valid(c, als),
    ensures
        inv_h(c, a_run(c, als), h_run(c, als)),
        n_run(c, n_of(c, als)) == n_bar(c, a_run(c, als), h_run(c, als)),
        n_valid(c, n_of(c, als)),
        n_trace(c, n_of(c, als)) == a_trace(als),
    decreases als.len(),
{
    if als.len() == 0 {
        lemma_h_init(c);
    } else {
        let prev = als.drop_last();
        let l = als.last();
        theorem_stage1(c, prev);
        lemma_a_push(c, prev, l);
        assert(prev.push(l) =~= als);
        let s = a_run(c, prev);
        let h = h_run(c, prev);
        lemma_h_push(c, prev, l);
        lemma_h_step(c, s, h, l);
        lemma_n_run_seq(c, n_of(c, prev), n_steps(c, s, h, l));
    }
}


// ================================================================================================
// Section 2: NL with a prophecy variable refines L
// ================================================================================================

/// NL with the prophecy: `p[i]` is the index into `rstate[i]` the current read will return.
pub struct NPS {
    pub ns: NS,
    pub p: Seq<nat>,
}

/// NL's labels, with the prophecy made at `BeginRd`.
pub enum NPL {
    BeginRd(nat, nat),
    EndRd(nat, nat),
    BeginWr(nat, int),
    DoWr(nat),
    EndWr(nat),
}

pub open spec fn strip(l: NPL) -> NLL {
    match l {
        NPL::BeginRd(i, k) => NLL::BeginRd(i),
        NPL::EndRd(i, k) => NLL::EndRd(i, k),
        NPL::BeginWr(j, v) => NLL::BeginWr(j, v),
        NPL::DoWr(j) => NLL::DoWr(j),
        NPL::EndWr(j) => NLL::EndWr(j),
    }
}

pub open spec fn np_init(c: Cfg) -> NPS {
    NPS { ns: n_init(c), p: Seq::new(c.nr, |i: int| 0nat) }
}

/// The prophecy is unconstrained when made and checked when the read ends: that is what makes adding it sound
/// (Section 3 constructs the one that is checked successfully).
pub open spec fn np_enabled(c: Cfg, s: NPS, l: NPL) -> bool {
    &&& n_enabled(c, s.ns, strip(l))
    &&& (l is EndRd ==> s.p[l->EndRd_0 as int] == l->EndRd_1)
}

pub open spec fn np_apply(c: Cfg, s: NPS, l: NPL) -> NPS {
    NPS {
        ns: n_apply(c, s.ns, strip(l)),
        p: match l {
            NPL::BeginRd(i, k) => s.p.update(i as int, k),
            _ => s.p,
        },
    }
}

pub open spec fn np_run(c: Cfg, ls: Seq<NPL>) -> NPS
    decreases ls.len(),
{
    if ls.len() == 0 { np_init(c) } else { np_apply(c, np_run(c, ls.drop_last()), ls.last()) }
}

pub open spec fn np_valid(c: Cfg, ls: Seq<NPL>) -> bool
    decreases ls.len(),
{
    if ls.len() == 0 {
        true
    } else {
        np_valid(c, ls.drop_last()) && np_enabled(c, np_run(c, ls.drop_last()), ls.last())
    }
}

pub open spec fn np_trace(c: Cfg, ls: Seq<NPL>) -> Seq<Ev>
    decreases ls.len(),
{
    if ls.len() == 0 {
        Seq::empty()
    } else {
        np_trace(c, ls.drop_last()) + n_vis(c, np_run(c, ls.drop_last()).ns, strip(ls.last()))
    }
}

pub proof fn lemma_np_push(c: Cfg, ls: Seq<NPL>, l: NPL)
    ensures
        np_run(c, ls.push(l)) == np_apply(c, np_run(c, ls), l),
        np_valid(c, ls.push(l)) == (np_valid(c, ls) && np_enabled(c, np_run(c, ls), l)),
        np_trace(c, ls.push(l)) == np_trace(c, ls) + n_vis(c, np_run(c, ls).ns, strip(l)),
{
    assert(ls.push(l).drop_last() =~= ls);
}

/// NL's own invariant: a reader's `rstate` is non-empty exactly while it reads.
pub open spec fn n_inv(c: Cfg, n: NS) -> bool {
    &&& n.mem.len() == c.nw
    &&& n.rif.len() == c.nr
    &&& n.rstate.len() == c.nr
    &&& n.wif.len() == c.nw
    &&& n.wst.len() == c.nw
    &&& forall|i: int| 0 <= i < c.nr ==> ((#[trigger] n.rstate[i]).len() > 0) == (n.rif[i] is Reading)
}

pub open spec fn np_wf(c: Cfg, s: NPS) -> bool {
    &&& n_inv(c, s.ns)
    &&& s.p.len() == c.nr
}

pub proof fn lemma_n_inv_step(c: Cfg, n: NS, l: NLL)
    requires
        n_inv(c, n),
        n_enabled(c, n, l),
    ensures
        n_inv(c, n_apply(c, n, l)),
{
    let n2 = n_apply(c, n, l);
    assert forall|i: int| 0 <= i < c.nr implies ((#[trigger] n2.rstate[i]).len() > 0) == (n2.rif[i] is Reading) by {
        match l {
            NLL::DoWr(j) => {
                if n.rstate[i].len() == 0 {
                    assert(n2.rstate[i] == n.rstate[i]);
                } else {
                    assert(n2.rstate[i] == n.rstate[i].push(n2.mem));
                }
            },
            _ => {},
        }
    }
}

/// The refinement mapping (their `istateBar`, Figure 25, without the stuttering variable): a reading reader's
/// istate is its output once the predicted element exists.
pub open spec fn rst_bar(n: NS, p: Seq<nat>, i: int) -> RSt {
    match n.rif[i] {
        RIf::Idle(m) => RSt::Out(m),
        RIf::Reading => if p[i] < n.rstate[i].len() { RSt::Out(n.rstate[i][p[i] as int]) } else { RSt::Cmd },
    }
}

pub open spec fn l_bar(c: Cfg, s: NPS) -> LS {
    LS {
        mem: s.ns.mem,
        rif: s.ns.rif,
        rst: Seq::new(c.nr, |i: int| rst_bar(s.ns, s.p, i)),
        wif: s.ns.wif,
        wst: s.ns.wst,
    }
}

/// After a write, the readers whose predicted element the write produced take their `DoRd` now.
pub open spec fn hit(n2: NS, p: Seq<nat>, r: int) -> bool {
    n2.rif[r] is Reading && p[r] + 1 == n2.rstate[r].len()
}

pub open spec fn dords(n2: NS, p: Seq<nat>, k: int) -> Seq<LL>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else {
        dords(n2, p, k - 1) + (if hit(n2, p, k - 1) { seq![LL::DoRd((k - 1) as nat)] } else { Seq::empty() })
    }
}

/// The L steps one NPL step corresponds to.
pub open spec fn l_steps(c: Cfg, s: NPS, l: NPL) -> Seq<LL> {
    match l {
        NPL::BeginRd(i, k) => if k == 0 { seq![LL::BeginRd(i), LL::DoRd(i)] } else { seq![LL::BeginRd(i)] },
        NPL::EndRd(i, k) => seq![LL::EndRd(i, s.ns.rstate[i as int][k as int])],
        NPL::BeginWr(j, v) => seq![LL::BeginWr(j, v)],
        NPL::DoWr(j) => seq![LL::DoWr(j)] + dords(n_apply(c, s.ns, NLL::DoWr(j)), s.p, c.nr as int),
        NPL::EndWr(j) => seq![LL::EndWr(j)],
    }
}

pub open spec fn l_apply_seq(c: Cfg, s: LS, ls: Seq<LL>) -> LS
    decreases ls.len(),
{
    if ls.len() == 0 { s } else { l_apply(c, l_apply_seq(c, s, ls.drop_last()), ls.last()) }
}

pub open spec fn l_enabled_seq(c: Cfg, s: LS, ls: Seq<LL>) -> bool
    decreases ls.len(),
{
    if ls.len() == 0 {
        true
    } else {
        l_enabled_seq(c, s, ls.drop_last()) && l_enabled(c, l_apply_seq(c, s, ls.drop_last()), ls.last())
    }
}

pub open spec fn l_vis_seq(ls: Seq<LL>) -> Seq<Ev>
    decreases ls.len(),
{
    if ls.len() == 0 { Seq::empty() } else { l_vis_seq(ls.drop_last()) + l_vis(ls.last()) }
}

pub proof fn lemma_l_seq_one(c: Cfg, s: LS, l: LL)
    ensures
        l_apply_seq(c, s, seq![l]) == l_apply(c, s, l),
        l_enabled_seq(c, s, seq![l]) == l_enabled(c, s, l),
        l_vis_seq(seq![l]) == l_vis(l),
{
    let e = Seq::<LL>::empty();
    assert(seq![l].drop_last() =~= e);
    assert(seq![l].last() == l);
    assert(l_apply_seq(c, s, e) == s);
    assert(l_enabled_seq(c, s, e));
    assert(l_vis_seq(e) == Seq::<Ev>::empty());
    assert(Seq::<Ev>::empty() + l_vis(l) =~= l_vis(l));
}

pub proof fn lemma_l_seq_concat(c: Cfg, s: LS, a: Seq<LL>, b: Seq<LL>)
    ensures
        l_apply_seq(c, s, a + b) == l_apply_seq(c, l_apply_seq(c, s, a), b),
        l_enabled_seq(c, s, a + b) == (l_enabled_seq(c, s, a) && l_enabled_seq(c, l_apply_seq(c, s, a), b)),
        l_vis_seq(a + b) == l_vis_seq(a) + l_vis_seq(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(l_vis_seq(a) + Seq::<Ev>::empty() =~= l_vis_seq(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_l_seq_concat(c, s, a, b.drop_last());
        assert(l_vis_seq(a) + l_vis_seq(b.drop_last()) + l_vis(b.last()) =~= l_vis_seq(a) + (l_vis_seq(
            b.drop_last(),
        ) + l_vis(b.last())));
    }
}

pub proof fn lemma_l_run_seq(c: Cfg, a: Seq<LL>, b: Seq<LL>)
    ensures
        l_run(c, a + b) == l_apply_seq(c, l_run(c, a), b),
        l_valid(c, a + b) == (l_valid(c, a) && l_enabled_seq(c, l_run(c, a), b)),
        l_trace(a + b) == l_trace(a) + l_vis_seq(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(l_trace(a) + Seq::<Ev>::empty() =~= l_trace(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_l_run_seq(c, a, b.drop_last());
        assert(l_trace(a) + l_vis_seq(b.drop_last()) + l_vis(b.last()) =~= l_trace(a) + (l_vis_seq(
            b.drop_last(),
        ) + l_vis(b.last())));
    }
}

/// The readers' istate after the write and the first `k` readers' `DoRd`s.
pub open spec fn rst_upto(c: Cfg, s: NPS, n2: NS, k: int) -> Seq<RSt> {
    Seq::new(c.nr, |r: int| if r < k && hit(n2, s.p, r) { RSt::Out(n2.rstate[r][s.p[r] as int]) } else { rst_bar(s.ns, s.p, r) })
}

/// The `DoRd`s after a write, one reader at a time.
pub proof fn lemma_dords(c: Cfg, s: NPS, j: nat, k: int)
    requires
        np_wf(c, s),
        n_enabled(c, s.ns, NLL::DoWr(j)),
        0 <= k <= c.nr,
    ensures
        ({
            let n2 = n_apply(c, s.ns, NLL::DoWr(j));
            let l1 = l_apply(c, l_bar(c, s), LL::DoWr(j));
            &&& l_enabled_seq(c, l1, dords(n2, s.p, k))
            &&& l_apply_seq(c, l1, dords(n2, s.p, k)) == LS { rst: rst_upto(c, s, n2, k), ..l1 }
            &&& l_vis_seq(dords(n2, s.p, k)) == Seq::<Ev>::empty()
        }),
    decreases k,
{
    let n2 = n_apply(c, s.ns, NLL::DoWr(j));
    let l1 = l_apply(c, l_bar(c, s), LL::DoWr(j));
    if k == 0 {
        assert(dords(n2, s.p, 0) =~= Seq::<LL>::empty());
        assert(rst_upto(c, s, n2, 0) =~= l1.rst);
    } else {
        lemma_dords(c, s, j, k - 1);
        let prev = dords(n2, s.p, k - 1);
        let lk = LS { rst: rst_upto(c, s, n2, k - 1), ..l1 };
        let r = k - 1;
        if hit(n2, s.p, r) {
            let step = seq![LL::DoRd(r as nat)];
            lemma_l_seq_concat(c, l1, prev, step);
            lemma_l_seq_one(c, lk, LL::DoRd(r as nat));
            // the reader is mid-read with its istate still the command
            assert(n2.rif[r] == s.ns.rif[r]);
            assert(s.ns.rstate[r].len() > 0);
            assert(n2.rstate[r] == s.ns.rstate[r].push(n2.mem));
            assert(rst_bar(s.ns, s.p, r) == RSt::Cmd);
            assert(lk.rst[r] == RSt::Cmd);
            assert(l_enabled(c, lk, LL::DoRd(r as nat)));
            assert(n2.rstate[r][s.p[r] as int] == n2.mem);
            assert(l_apply(c, lk, LL::DoRd(r as nat)).rst =~= rst_upto(c, s, n2, k));
            assert(l_vis_seq(prev) + l_vis_seq(step) =~= Seq::<Ev>::empty());
        } else {
            assert(dords(n2, s.p, k) =~= prev);
            assert(rst_upto(c, s, n2, k) =~= rst_upto(c, s, n2, k - 1));
        }
    }
}

/// After the write and every hit reader's `DoRd`, the istates are the mapping's.
pub proof fn lemma_rst_final(c: Cfg, s: NPS, j: nat)
    requires
        np_wf(c, s),
        n_enabled(c, s.ns, NLL::DoWr(j)),
    ensures
        rst_upto(c, s, n_apply(c, s.ns, NLL::DoWr(j)), c.nr as int) == l_bar(c, np_apply(c, s, NPL::DoWr(j))).rst,
{
    let n2 = n_apply(c, s.ns, NLL::DoWr(j));
    let s2 = np_apply(c, s, NPL::DoWr(j));
    assert forall|r: int| 0 <= r < c.nr implies rst_upto(c, s, n2, c.nr as int)[r] == #[trigger] l_bar(c, s2).rst[r] by {
        assert(s2.ns == n2);
        assert(s2.p == s.p);
        match s.ns.rif[r] {
            RIf::Idle(m) => {
                assert(s.ns.rstate[r].len() == 0);
                assert(n2.rstate[r] == s.ns.rstate[r]);
            },
            RIf::Reading => {
                assert(s.ns.rstate[r].len() > 0);
                assert(n2.rstate[r] == s.ns.rstate[r].push(n2.mem));
                if s.p[r] < s.ns.rstate[r].len() {
                    assert(n2.rstate[r][s.p[r] as int] == s.ns.rstate[r][s.p[r] as int]);
                }
            },
        }
    }
    assert(rst_upto(c, s, n2, c.nr as int) =~= l_bar(c, s2).rst);
}

/// Every NPL step keeps well-formedness and simulates its L steps, with the same visible events.
pub proof fn lemma_p_step(c: Cfg, s: NPS, l: NPL)
    requires
        np_wf(c, s),
        np_enabled(c, s, l),
    ensures
        np_wf(c, np_apply(c, s, l)),
        l_enabled_seq(c, l_bar(c, s), l_steps(c, s, l)),
        l_apply_seq(c, l_bar(c, s), l_steps(c, s, l)) == l_bar(c, np_apply(c, s, l)),
        l_vis_seq(l_steps(c, s, l)) == n_vis(c, s.ns, strip(l)),
{
    let s2 = np_apply(c, s, l);
    let b = l_bar(c, s);
    let b2 = l_bar(c, s2);
    lemma_n_inv_step(c, s.ns, strip(l));
    match l {
        NPL::BeginRd(i, k) => {
            let ii = i as int;
            let st = LL::BeginRd(i);
            lemma_l_seq_one(c, b, st);
            let m1 = l_apply(c, b, st);
            if k == 0 {
                lemma_l_seq_concat(c, b, seq![st], seq![LL::DoRd(i)]);
                lemma_l_seq_one(c, m1, LL::DoRd(i));
                assert(seq![st] + seq![LL::DoRd(i)] =~= seq![st, LL::DoRd(i)]);
                assert(m1.rst[ii] == RSt::Cmd);
                let m2 = l_apply(c, m1, LL::DoRd(i));
                assert(s2.ns.rstate[ii] == seq![s.ns.mem]);
                assert(s2.ns.rstate[ii][0] == s.ns.mem);
                assert(m2.rst =~= b2.rst);
                assert(m2 == b2);
                assert(l_vis(st) + l_vis(LL::DoRd(i)) =~= n_vis(c, s.ns, strip(l)));
            } else {
                assert(m1.rst =~= b2.rst);
                assert(m1 == b2);
            }
        },
        NPL::EndRd(i, k) => {
            let ii = i as int;
            let m = s.ns.rstate[ii][k as int];
            let st = LL::EndRd(i, m);
            lemma_l_seq_one(c, b, st);
            assert(b.rst[ii] == RSt::Out(m));
            assert(l_apply(c, b, st).rst =~= b2.rst);
            assert(l_apply(c, b, st) == b2);
        },
        NPL::BeginWr(j, v) => {
            let st = LL::BeginWr(j, v);
            lemma_l_seq_one(c, b, st);
            assert(l_apply(c, b, st).rst =~= b2.rst);
            assert(l_apply(c, b, st) == b2);
        },
        NPL::EndWr(j) => {
            let st = LL::EndWr(j);
            lemma_l_seq_one(c, b, st);
            assert(l_apply(c, b, st).rst =~= b2.rst);
            assert(l_apply(c, b, st) == b2);
        },
        NPL::DoWr(j) => {
            let st = LL::DoWr(j);
            let n2 = n_apply(c, s.ns, NLL::DoWr(j));
            let ds = dords(n2, s.p, c.nr as int);
            lemma_l_seq_one(c, b, st);
            lemma_l_seq_concat(c, b, seq![st], ds);
            let l1 = l_apply(c, b, st);
            lemma_dords(c, s, j, c.nr as int);
            lemma_rst_final(c, s, j);
            assert(LS { rst: rst_upto(c, s, n2, c.nr as int), ..l1 } == b2);
            assert(l_vis(st) + Seq::<Ev>::empty() =~= n_vis(c, s.ns, strip(l)));
        },
    }
}

pub proof fn lemma_np_init(c: Cfg)
    ensures
        np_wf(c, np_init(c)),
        l_bar(c, np_init(c)) == l_init(c),
{
    assert(l_bar(c, np_init(c)).rst =~= l_init(c).rst);
}

/// The L label sequence an NPL execution maps to.
pub open spec fn l_of(c: Cfg, ls: Seq<NPL>) -> Seq<LL>
    decreases ls.len(),
{
    if ls.len() == 0 {
        Seq::empty()
    } else {
        l_of(c, ls.drop_last()) + l_steps(c, np_run(c, ls.drop_last()), ls.last())
    }
}

pub proof fn theorem_stage2(c: Cfg, ls: Seq<NPL>)
    requires
        np_valid(c, ls),
    ensures
        np_wf(c, np_run(c, ls)),
        l_run(c, l_of(c, ls)) == l_bar(c, np_run(c, ls)),
        l_valid(c, l_of(c, ls)),
        l_trace(l_of(c, ls)) == np_trace(c, ls),
    decreases ls.len(),
{
    if ls.len() == 0 {
        lemma_np_init(c);
    } else {
        let prev = ls.drop_last();
        let l = ls.last();
        theorem_stage2(c, prev);
        lemma_np_push(c, prev, l);
        assert(prev.push(l) =~= ls);
        let s = np_run(c, prev);
        lemma_p_step(c, s, l);
        lemma_l_run_seq(c, l_of(c, prev), l_steps(c, s, l));
    }
}

// ================================================================================================
// Section 3: the prophecy read off the future
// ================================================================================================

/// What reader i's read that is open at position t will return: the index its next `EndRd` carries (0 if none).
pub open spec fn next_end(ls: Seq<NLL>, t: int, i: nat) -> nat
    decreases ls.len() - t,
{
    if t + 1 >= ls.len() || t < -1 {
        0
    } else {
        match ls[t + 1] {
            NLL::EndRd(r, k) => if r == i { k } else { next_end(ls, t + 1, i) },
            _ => next_end(ls, t + 1, i),
        }
    }
}

pub open spec fn lift(ls: Seq<NLL>, t: int) -> NPL {
    match ls[t] {
        NLL::BeginRd(i) => NPL::BeginRd(i, next_end(ls, t, i)),
        NLL::EndRd(i, k) => NPL::EndRd(i, k),
        NLL::BeginWr(j, v) => NPL::BeginWr(j, v),
        NLL::DoWr(j) => NPL::DoWr(j),
        NLL::EndWr(j) => NPL::EndWr(j),
    }
}

pub open spec fn np_of(ls: Seq<NLL>) -> Seq<NPL> {
    Seq::new(ls.len(), |t: int| lift(ls, t))
}

pub open spec fn is_begin(l: NLL, i: nat) -> bool {
    l is BeginRd && l->BeginRd_0 == i
}

pub open spec fn is_end_of(l: NLL, i: nat) -> bool {
    l is EndRd && l->EndRd_0 == i
}

/// The position of the last `BeginRd(i)` before t (-1 if none).
pub open spec fn last_begin(ls: Seq<NLL>, t: int, i: nat) -> int
    decreases t,
{
    if t <= 0 {
        -1
    } else if is_begin(ls[t - 1], i) {
        t - 1
    } else {
        last_begin(ls, t - 1, i)
    }
}

/// The induction's invariant at prefix t: the NPL run agrees with the NL run, and every open read's prophecy
/// is what its next `EndRd` carries.
/// Reader i's prophecy at prefix t is what its next `EndRd` carries, and no `EndRd(i)` lies between.
pub open spec fn proph_ok(ls: Seq<NLL>, t: int, i: nat, p: nat) -> bool {
    let b = last_begin(ls, t, i);
    &&& 0 <= b < t
    &&& p == next_end(ls, b, i)
    &&& forall|x: int| b < x < t ==> !is_end_of(#[trigger] ls[x], i)
}

pub open spec fn pinv(c: Cfg, ls: Seq<NLL>, t: int) -> bool {
    let s = np_run(c, np_of(ls).take(t));
    &&& s.ns == n_run(c, ls.take(t))
    &&& s.p.len() == c.nr
    &&& forall|i: nat| i < c.nr && s.ns.rif[i as int] is Reading ==> #[trigger] proph_ok(ls, t, i, s.p[i as int])
}

pub proof fn lemma_next_end_hits(ls: Seq<NLL>, b: int, t: int, i: nat, k: nat)
    requires
        -1 <= b < t < ls.len(),
        ls[t] == NLL::EndRd(i, k),
        forall|x: int| b < x < t ==> !is_end_of(#[trigger] ls[x], i),
    ensures
        next_end(ls, b, i) == k,
    decreases t - b,
{
    if b + 1 == t {
    } else {
        assert(!is_end_of(ls[b + 1], i));
        lemma_next_end_hits(ls, b + 1, t, i, k);
    }
}

pub proof fn lemma_take_push_n(ls: Seq<NLL>, t: int)
    requires
        0 <= t < ls.len(),
    ensures
        ls.take(t + 1) == ls.take(t).push(ls[t]),
        np_of(ls).take(t + 1) == np_of(ls).take(t).push(lift(ls, t)),
{
    assert(ls.take(t + 1) =~= ls.take(t).push(ls[t]));
    assert(np_of(ls).take(t + 1) =~= np_of(ls).take(t).push(lift(ls, t)));
}

pub proof fn theorem_stage3(c: Cfg, ls: Seq<NLL>, t: int)
    requires
        n_valid(c, ls),
        0 <= t <= ls.len(),
    ensures
        np_valid(c, np_of(ls).take(t)),
        pinv(c, ls, t),
        np_trace(c, np_of(ls).take(t)) == n_trace(c, ls.take(t)),
    decreases t,
{
    if t == 0 {
        assert(np_of(ls).take(0) =~= Seq::<NPL>::empty());
        assert(ls.take(0) =~= Seq::<NLL>::empty());
        let s = np_run(c, Seq::<NPL>::empty());
        assert forall|i: nat| i < c.nr && s.ns.rif[i as int] is Reading implies #[trigger] proph_ok(ls, 0, i, s.p[i as int]) by {
            assert(s.ns.rif[i as int] is Idle);
        }
    } else {
        theorem_stage3(c, ls, t - 1);
        let u = t - 1;
        lemma_take_push_n(ls, u);
        let l = ls[u];
        let pl = lift(ls, u);
        let s = np_run(c, np_of(ls).take(u));
        let s2 = np_apply(c, s, pl);
        lemma_np_push(c, np_of(ls).take(u), pl);
        lemma_n_push(c, ls.take(u), l);
        assert(np_run(c, np_of(ls).take(t)) == s2);
        assert(strip(pl) == l);
        // the NL step is enabled, because the NL execution is valid
        assert(n_valid(c, ls.take(t))) by {
            lemma_n_valid_prefix(c, ls, t);
        }
        assert(n_enabled(c, s.ns, l));
        lemma_n_wf(c, ls.take(u));
        // the prophecy check at an EndRd
        match l {
            NLL::EndRd(i, k) => {
                assert(proph_ok(ls, u, i, s.p[i as int]));
                let b = last_begin(ls, u, i);
                lemma_next_end_hits(ls, b, u, i, k);
            },
            _ => {},
        }
        assert(np_enabled(c, s, pl));
        // the invariant at t
        assert forall|i: nat| i < c.nr && s2.ns.rif[i as int] is Reading implies #[trigger] proph_ok(ls, t, i, s2.p[i as int]) by {
            if is_begin(l, i) {
                assert(last_begin(ls, t, i) == u);
                assert(s2.p[i as int] == next_end(ls, u, i));
                assert forall|x: int| u < x < t implies !is_end_of(#[trigger] ls[x], i) by {}
            } else {
                assert(last_begin(ls, t, i) == last_begin(ls, u, i));
                assert(s.ns.rif[i as int] is Reading);
                assert(proph_ok(ls, u, i, s.p[i as int]));
                let b = last_begin(ls, u, i);
                assert(s2.p[i as int] == s.p[i as int]);
                assert(!is_end_of(l, i));
                assert forall|x: int| b < x < t implies !is_end_of(#[trigger] ls[x], i) by {
                    if x < u {
                        assert(!is_end_of(ls[x], i));
                    }
                }
            }
        }
    }
}

pub proof fn lemma_n_valid_prefix(c: Cfg, ls: Seq<NLL>, t: int)
    requires
        n_valid(c, ls),
        0 <= t <= ls.len(),
    ensures
        n_valid(c, ls.take(t)),
    decreases ls.len() - t,
{
    if t == ls.len() {
        assert(ls.take(t) =~= ls);
    } else {
        lemma_n_valid_prefix(c, ls, t + 1);
        assert(ls.take(t + 1).drop_last() =~= ls.take(t));
    }
}

// ================================================================================================
// Section 4: composition
// ================================================================================================

/// The theorem: every execution of AfekSimplified has a LinearSnapshot execution with the same visible events,
/// by way of the history variable (stage 1), the prophecy's construction (stage 3) and the prophecy (stage 2).
pub proof fn theorem_aux(c: Cfg, als: Seq<AL>) -> (lls: Seq<LL>)
    requires
        c.nw > 0,
        a_valid(c, als),
    ensures
        l_valid(c, lls),
        l_trace(lls) == a_trace(als),
{
    theorem_stage1(c, als);
    let nls = n_of(c, als);
    theorem_stage3(c, nls, nls.len() as int);
    assert(np_of(nls).take(nls.len() as int) =~= np_of(nls));
    assert(nls.take(nls.len() as int) =~= nls);
    let npls = np_of(nls);
    theorem_stage2(c, npls);
    l_of(c, npls)
}

} // verus!
