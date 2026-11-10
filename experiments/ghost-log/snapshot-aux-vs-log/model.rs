//! The two specifications of Lamport and Merz, "Auxiliary Variables in TLA+" (arXiv 1703.05121), Section 6,
//! as Verus state machines.
//!
//! - `L`: LinearSnapshot (their Figure 19): a linearizable snapshot object. A read is BeginRd, DoRd (internal: it
//!   takes the snapshot), EndRd; a write is BeginWr, DoWr (internal: it writes the register), EndWr.
//! - `A`: AfekSimplified (their Figure 20): the simplified algorithm of Afek et al. Registers carry a write count;
//!   a reader scans every register twice (Rd1, then Rd2) and returns the first scan when the two scans agree,
//!   otherwise starts over.
//!
//! Both machines are deterministic given their labels, so an execution is a label sequence: `run` folds the
//! steps from the initial state and `valid` says every step was enabled. The observable behaviour is the
//! sequence of visible events (`Ev`): the begin and end of every operation.
use vstd::prelude::*;

verus! {

pub struct Cfg {
    pub nr: nat,  // readers 0..nr
    pub nw: nat,  // writers (and registers) 0..nw
}

pub type Mem = Seq<int>;

pub open spec fn init_mem(c: Cfg) -> Mem {
    Seq::new(c.nw, |j: int| 0int)
}

/// The visible events: what a client of the object observes.
pub enum Ev {
    BeginRd(nat),
    EndRd(nat, Mem),
    BeginWr(nat, int),
    EndWr(nat),
}

// ------------------------------------------------------------------------------------------------
// L: LinearSnapshot
// ------------------------------------------------------------------------------------------------

/// A reader's interface: its last output (idle), or NotMemVal (a read is in progress).
pub enum RIf {
    Idle(Mem),
    Reading,
}

/// A reader's `istate`: the output of its operation (`Out`), or its command, NotMemVal (`Cmd`, not yet done).
pub enum RSt {
    Out(Mem),
    Cmd,
}

/// A writer's interface: NotRegVal (idle) or the value being written.
pub enum WIf {
    Idle,
    Writing(int),
}

/// A writer's `istate`: NotRegVal (`Out`, done) or the command (`Cmd(v)`, not yet done).
pub enum WSt {
    Out,
    Cmd(int),
}

pub struct LS {
    pub mem: Mem,
    pub rif: Seq<RIf>,
    pub rst: Seq<RSt>,
    pub wif: Seq<WIf>,
    pub wst: Seq<WSt>,
}

pub enum LL {
    BeginRd(nat),
    DoRd(nat),
    EndRd(nat, Mem),
    BeginWr(nat, int),
    DoWr(nat),
    EndWr(nat),
}

pub open spec fn l_init(c: Cfg) -> LS {
    LS {
        mem: init_mem(c),
        rif: Seq::new(c.nr, |i: int| RIf::Idle(init_mem(c))),
        rst: Seq::new(c.nr, |i: int| RSt::Out(init_mem(c))),
        wif: Seq::new(c.nw, |j: int| WIf::Idle),
        wst: Seq::new(c.nw, |j: int| WSt::Out),
    }
}

pub open spec fn l_enabled(c: Cfg, s: LS, l: LL) -> bool {
    match l {
        LL::BeginRd(i) => i < c.nr && s.rif[i as int] is Idle,
        LL::DoRd(i) => i < c.nr && s.rif[i as int] is Reading && s.rst[i as int] is Cmd,
        LL::EndRd(i, m) => i < c.nr && s.rif[i as int] is Reading && s.rst[i as int] == RSt::Out(m),
        LL::BeginWr(j, v) => j < c.nw && s.wif[j as int] is Idle,
        LL::DoWr(j) => j < c.nw && s.wif[j as int] is Writing && s.wst[j as int] is Cmd,
        LL::EndWr(j) => j < c.nw && s.wif[j as int] is Writing && s.wst[j as int] is Out,
    }
}

pub open spec fn l_apply(c: Cfg, s: LS, l: LL) -> LS {
    match l {
        LL::BeginRd(i) => LS {
            rif: s.rif.update(i as int, RIf::Reading),
            rst: s.rst.update(i as int, RSt::Cmd),
            ..s
        },
        LL::DoRd(i) => LS { rst: s.rst.update(i as int, RSt::Out(s.mem)), ..s },
        LL::EndRd(i, m) => LS { rif: s.rif.update(i as int, RIf::Idle(m)), ..s },
        LL::BeginWr(j, v) => LS {
            wif: s.wif.update(j as int, WIf::Writing(v)),
            wst: s.wst.update(j as int, WSt::Cmd(v)),
            ..s
        },
        LL::DoWr(j) => LS {
            mem: s.mem.update(j as int, s.wst[j as int]->Cmd_0),
            wst: s.wst.update(j as int, WSt::Out),
            ..s
        },
        LL::EndWr(j) => LS { wif: s.wif.update(j as int, WIf::Idle), ..s },
    }
}

pub open spec fn l_run(c: Cfg, ls: Seq<LL>) -> LS
    decreases ls.len(),
{
    if ls.len() == 0 { l_init(c) } else { l_apply(c, l_run(c, ls.drop_last()), ls.last()) }
}

pub open spec fn l_valid(c: Cfg, ls: Seq<LL>) -> bool
    decreases ls.len(),
{
    if ls.len() == 0 {
        true
    } else {
        l_valid(c, ls.drop_last()) && l_enabled(c, l_run(c, ls.drop_last()), ls.last())
    }
}

pub open spec fn l_vis(l: LL) -> Seq<Ev> {
    match l {
        LL::BeginRd(i) => seq![Ev::BeginRd(i)],
        LL::EndRd(i, m) => seq![Ev::EndRd(i, m)],
        LL::BeginWr(j, v) => seq![Ev::BeginWr(j, v)],
        LL::EndWr(j) => seq![Ev::EndWr(j)],
        _ => Seq::empty(),
    }
}

pub open spec fn l_trace(ls: Seq<LL>) -> Seq<Ev>
    decreases ls.len(),
{
    if ls.len() == 0 { Seq::empty() } else { l_trace(ls.drop_last()) + l_vis(ls.last()) }
}

// ------------------------------------------------------------------------------------------------
// A: AfekSimplified
// ------------------------------------------------------------------------------------------------

/// A register: its value and the number of times it has been written.
pub type Pair = (int, nat);

/// One scan: for each register, the pair read (or None, not read yet).
pub type Scan = Seq<Option<Pair>>;

pub struct AS {
    pub imem: Seq<Pair>,
    pub wrnum: Seq<nat>,
    pub wif: Seq<WIf>,
    pub rif: Seq<RIf>,
    pub rd1: Seq<Scan>,
    pub rd2: Seq<Scan>,
}

pub enum AL {
    BeginWr(nat, int),
    DoWr(nat),
    EndWr(nat),
    BeginRd(nat),
    Rd1(nat, nat),  // reader, register
    Rd2(nat, nat),
    EndRd(nat, Mem),  // TryEndRd when the two scans agree
    Retry(nat),  // TryEndRd when they do not
}

pub open spec fn empty_scan(c: Cfg) -> Scan {
    Seq::new(c.nw, |j: int| None::<Pair>)
}

pub open spec fn full(c: Cfg, r: Scan) -> bool {
    r.len() == c.nw && forall|j: int| 0 <= j < c.nw ==> (#[trigger] r[j]) is Some
}

pub open spec fn vals(c: Cfg, r: Scan) -> Mem {
    Seq::new(c.nw, |j: int| r[j]->Some_0.0)
}

pub open spec fn a_init(c: Cfg) -> AS {
    AS {
        imem: Seq::new(c.nw, |j: int| (0int, 0nat)),
        wrnum: Seq::new(c.nw, |j: int| 0nat),
        wif: Seq::new(c.nw, |j: int| WIf::Idle),
        rif: Seq::new(c.nr, |i: int| RIf::Idle(init_mem(c))),
        rd1: Seq::new(c.nr, |i: int| empty_scan(c)),
        rd2: Seq::new(c.nr, |i: int| empty_scan(c)),
    }
}

pub open spec fn a_enabled(c: Cfg, s: AS, l: AL) -> bool {
    match l {
        AL::BeginWr(j, v) => j < c.nw && s.wif[j as int] is Idle,
        AL::DoWr(j) => j < c.nw && s.wif[j as int] is Writing && s.imem[j as int].1 != s.wrnum[j as int],
        AL::EndWr(j) => j < c.nw && s.wif[j as int] is Writing && s.imem[j as int].1 == s.wrnum[j as int],
        AL::BeginRd(i) => i < c.nr && s.rif[i as int] is Idle,
        AL::Rd1(i, j) => i < c.nr && j < c.nw && s.rif[i as int] is Reading && s.rd1[i as int][j as int] is None,
        AL::Rd2(i, j) => i < c.nr && j < c.nw && s.rif[i as int] is Reading && full(c, s.rd1[i as int])
            && s.rd2[i as int][j as int] is None,
        AL::EndRd(i, m) => i < c.nr && s.rif[i as int] is Reading && full(c, s.rd1[i as int])
            && full(c, s.rd2[i as int]) && s.rd1[i as int] == s.rd2[i as int] && m == vals(c, s.rd1[i as int]),
        AL::Retry(i) => i < c.nr && s.rif[i as int] is Reading && full(c, s.rd1[i as int])
            && full(c, s.rd2[i as int]) && s.rd1[i as int] != s.rd2[i as int],
    }
}

pub open spec fn a_apply(c: Cfg, s: AS, l: AL) -> AS {
    match l {
        AL::BeginWr(j, v) => AS {
            wrnum: s.wrnum.update(j as int, s.wrnum[j as int] + 1),
            wif: s.wif.update(j as int, WIf::Writing(v)),
            ..s
        },
        AL::DoWr(j) => AS { imem: s.imem.update(j as int, (s.wif[j as int]->Writing_0, s.wrnum[j as int])), ..s },
        AL::EndWr(j) => AS { wif: s.wif.update(j as int, WIf::Idle), ..s },
        AL::BeginRd(i) => AS { rif: s.rif.update(i as int, RIf::Reading), ..s },
        AL::Rd1(i, j) => AS {
            rd1: s.rd1.update(i as int, s.rd1[i as int].update(j as int, Some(s.imem[j as int]))),
            ..s
        },
        AL::Rd2(i, j) => AS {
            rd2: s.rd2.update(i as int, s.rd2[i as int].update(j as int, Some(s.imem[j as int]))),
            ..s
        },
        AL::EndRd(i, m) => AS {
            rif: s.rif.update(i as int, RIf::Idle(m)),
            rd1: s.rd1.update(i as int, empty_scan(c)),
            rd2: s.rd2.update(i as int, empty_scan(c)),
            ..s
        },
        AL::Retry(i) => AS {
            rd1: s.rd1.update(i as int, empty_scan(c)),
            rd2: s.rd2.update(i as int, empty_scan(c)),
            ..s
        },
    }
}

pub open spec fn a_run(c: Cfg, ls: Seq<AL>) -> AS
    decreases ls.len(),
{
    if ls.len() == 0 { a_init(c) } else { a_apply(c, a_run(c, ls.drop_last()), ls.last()) }
}

pub open spec fn a_valid(c: Cfg, ls: Seq<AL>) -> bool
    decreases ls.len(),
{
    if ls.len() == 0 {
        true
    } else {
        a_valid(c, ls.drop_last()) && a_enabled(c, a_run(c, ls.drop_last()), ls.last())
    }
}

pub open spec fn a_vis(l: AL) -> Seq<Ev> {
    match l {
        AL::BeginRd(i) => seq![Ev::BeginRd(i)],
        AL::EndRd(i, m) => seq![Ev::EndRd(i, m)],
        AL::BeginWr(j, v) => seq![Ev::BeginWr(j, v)],
        AL::EndWr(j) => seq![Ev::EndWr(j)],
        _ => Seq::empty(),
    }
}

pub open spec fn a_trace(ls: Seq<AL>) -> Seq<Ev>
    decreases ls.len(),
{
    if ls.len() == 0 { Seq::empty() } else { a_trace(ls.drop_last()) + a_vis(ls.last()) }
}

// ------------------------------------------------------------------------------------------------
// Shared facts about label sequences
// ------------------------------------------------------------------------------------------------

/// `l_run` and `l_valid` of a sequence with one more label.
pub proof fn lemma_l_push(c: Cfg, ls: Seq<LL>, l: LL)
    ensures
        l_run(c, ls.push(l)) == l_apply(c, l_run(c, ls), l),
        l_valid(c, ls.push(l)) == (l_valid(c, ls) && l_enabled(c, l_run(c, ls), l)),
        l_trace(ls.push(l)) == l_trace(ls) + l_vis(l),
{
    assert(ls.push(l).drop_last() =~= ls);
}

pub proof fn lemma_a_push(c: Cfg, ls: Seq<AL>, l: AL)
    ensures
        a_run(c, ls.push(l)) == a_apply(c, a_run(c, ls), l),
        a_valid(c, ls.push(l)) == (a_valid(c, ls) && a_enabled(c, a_run(c, ls), l)),
        a_trace(ls.push(l)) == a_trace(ls) + a_vis(l),
{
    assert(ls.push(l).drop_last() =~= ls);
}

} // verus!
