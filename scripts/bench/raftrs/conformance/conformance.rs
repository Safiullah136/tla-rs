// Contract-conformance tests for trusted bodies (roadmap A13 item 5). The
// differential test runs the same code on both sides, so it cannot catch a wrong
// `external_body` contract; these tests run the real code and check each contract,
// clause by clause, in plain Rust. Compile with --no-verify, like the harness.
//
// Changer: every configuration reachable from the stable ones over nodes 1..=3
// (node 4 starts unknown), within `DEPTH` accepted changes, and from each one
// every simple change, every joint entry of up to `MAX_BATCH` singles (repeated
// ids included) with both `auto_leave` values, and the leave. The contracts are
// those of `simple_gated`, `enter_joint_gated` and `leave_joint_gated`
// (`confchange/changer.rs`); `conf_shape_ok` is checked on every state reached.
//
// Storage: random walks over `MemStorageCore` (appends, hard-state writes,
// compactions, snapshots applied and taken) checking the observable clauses of the
// three trusted bodies, `compact`, `apply_snapshot` and `snapshot` (`storage.rs`).
// The ghost history (`spec_hist`, a snapshot's `prefix`) is erased and not checked.
#![feature(allocator_api)]
#![allow(unused_imports, dead_code, unused_variables, unused_mut, non_snake_case)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;
#[path = "../ports/mod.rs"] mod ports;
#[path = "../protocol/mod.rs"] mod protocol;
use ports::raftrs::{Changer, ProgressTracker};
use ports::raftrs::eraftpb::{ConfChangeSingle, ConfChangeType};
use std::collections::{BTreeSet, HashSet as StdSet};
use ports::raftrs::storage::MemStorage;
use ports::raftrs::Storage;
use ports::raftrs::eraftpb::{ConfState, Entry, HardState, Snapshot};

type S = BTreeSet<u64>;
const IDS: [u64; 4] = [1, 2, 3, 4];
const TYS: [ConfChangeType; 3] = [ConfChangeType::AddNode, ConfChangeType::RemoveNode, ConfChangeType::AddLearnerNode];
const DEPTH: usize = 3;
const MAX_BATCH: usize = 3;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct View { inc: S, out: S, l: S, ln: S, auto: bool, tr: S }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MapChangeType { Add, Remove }
type MapChange = Vec<(u64, MapChangeType)>;
/// An accepted change: the configuration and the change log, as plain data.
type Res = Option<((S, S, S, S, bool), MapChange)>;

// The tracker's `Configuration` and the Changer's `MapChangeType` are not exported
// (nor are they upstream), so a result is read into plain data where its type is
// inferred; `$add` is an `Add` taken from a known change.
macro_rules! cfg_view {
    ($c:expr) => {{
        let c = $c;
        (c.voters.incoming.iter().copied().collect::<S>(), c.voters.outgoing.iter().copied().collect::<S>(),
         c.learners.iter().copied().collect::<S>(), c.learners_next.iter().copied().collect::<S>(), c.auto_leave)
    }};
}
macro_rules! plain {
    ($r:expr, $add:expr) => {
        match &$r {
            Ok((c, ch)) => Some((cfg_view!(c), ch.iter().map(|(i, t)| (*i, if *t == $add { MapChangeType::Add } else { MapChangeType::Remove })).collect::<MapChange>())),
            Err(_) => None,
        }
    };
}

fn view(t: &ProgressTracker) -> View {
    let (inc, out, l, ln, auto) = cfg_view!(t.conf());
    View { inc, out, l, ln, auto, tr: t.iter().map(|(id, _)| *id).collect() }
}

fn cc(id: u64, ty: ConfChangeType) -> ConfChangeSingle {
    let mut c = ConfChangeSingle::default(); c.node_id = id; c.set_change_type(ty); c
}

fn u(a: &S, b: &S) -> S { a.union(b).copied().collect() }
fn d(a: &S, b: &S) -> S { a.difference(b).copied().collect() }
fn i(a: &S, b: &S) -> S { a.intersection(b).copied().collect() }

/// `conf_shape_ok` (tracker.rs).
fn shape_ok(v: &View) -> bool {
    let all = u(&u(&v.inc, &v.out), &u(&v.l, &v.ln));
    v.tr == all
        && i(&v.l, &v.inc).is_empty() && i(&v.l, &v.out).is_empty()
        && v.ln.is_subset(&v.out) && i(&v.ln, &v.inc).is_empty() && i(&v.ln, &v.l).is_empty()
        && (!v.out.is_empty() || (v.ln.is_empty() && !v.auto))
}

/// `last_change` (alpha.rs).
fn last_change(cs: &[ConfChangeSingle], id: u64) -> Option<ConfChangeType> {
    cs.iter().rev().find(|c| c.node_id == id).map(|c| c.get_change_type())
}
fn removed_in(cs: &[ConfChangeSingle], id: u64) -> bool {
    cs.iter().any(|c| c.node_id == id && c.get_change_type() == ConfChangeType::RemoveNode)
}
fn ids_of(cs: &[ConfChangeSingle]) -> S { cs.iter().map(|c| c.node_id).collect() }
fn with_last(cs: &[ConfChangeSingle], p: impl Fn(Option<ConfChangeType>) -> bool) -> S {
    ids_of(cs).into_iter().filter(|id| p(last_change(cs, *id))).collect()
}
fn adds_of(cs: &[ConfChangeSingle]) -> S { with_last(cs, |t| t == Some(ConfChangeType::AddNode)) }
fn removes_of(cs: &[ConfChangeSingle]) -> S {
    with_last(cs, |t| t == Some(ConfChangeType::RemoveNode) || t == Some(ConfChangeType::AddLearnerNode))
}
fn learners_of(cs: &[ConfChangeSingle]) -> S { with_last(cs, |t| t == Some(ConfChangeType::AddLearnerNode)) }

/// `last_map_change` (tracker.rs).
fn last_map(ch: &MapChange, id: u64) -> Option<MapChangeType> {
    ch.iter().rev().find(|(i, _)| *i == id).map(|(_, t)| *t)
}

struct Fail(String);
fn check(ok: bool, what: &str, pre: &View, op: &str, fails: &mut Vec<Fail>) {
    if !ok { fails.push(Fail(format!("{what}: pre={pre:?} op={op}"))); }
}

fn check_simple(pre: &View, c: &ConfChangeSingle, r: &Res, fails: &mut Vec<Fail>) {
    let (id, ty) = (c.node_id, c.get_change_type());
    let op = format!("simple {ty:?}({id})");
    let mut v_rm = pre.inc.clone(); v_rm.remove(&id);
    let ok_expected = pre.out.is_empty() && (ty == ConfChangeType::AddNode || !v_rm.is_empty());
    check(r.is_some() == ok_expected, "simple_gated: Ok iff", pre, &op, fails);
    let Some(((inc, out, l, ln, auto), ch)) = r.clone() else { return };
    let ch = &ch;
    check(out.is_empty() && ln.is_empty() && !auto, "simple_gated: stable result", pre, &op, fails);
    let add = |s: &S| { let mut s = s.clone(); s.insert(id); s };
    let rm = |s: &S| { let mut s = s.clone(); s.remove(&id); s };
    let tracked = pre.tr.contains(&id);
    let none: MapChange = vec![];
    let one = |t| -> MapChange { vec![(id, t)] };
    let exp = match ty {
        ConfChangeType::AddNode => (add(&pre.inc), rm(&pre.l), if tracked { none } else { one(MapChangeType::Add) }),
        ConfChangeType::RemoveNode => (rm(&pre.inc), rm(&pre.l), if tracked { one(MapChangeType::Remove) } else { none }),
        _ if pre.l.contains(&id) => (pre.inc.clone(), pre.l.clone(), none),
        _ => (rm(&pre.inc), add(&pre.l), if tracked { none } else { one(MapChangeType::Add) }),
    };
    check(inc == exp.0, "simple_gated: voters", pre, &op, fails);
    check(l == exp.1, "simple_gated: learners", pre, &op, fails);
    check(*ch == exp.2, "simple_gated: change log", pre, &op, fails);
}

fn check_enter(pre: &View, auto_leave: bool, cs: &[ConfChangeSingle], r: &Res, fails: &mut Vec<Fail>) {
    let op = format!("enter_joint auto_leave={auto_leave} {:?}", cs.iter().map(|c| (c.get_change_type(), c.node_id)).collect::<Vec<_>>());
    let v = &pre.inc;
    let inc_exp = u(&d(v, &removes_of(cs)), &adds_of(cs));
    let ok_expected = pre.out.is_empty() && !v.is_empty() && !inc_exp.is_empty();
    check(r.is_some() == ok_expected, "enter_joint_gated: Ok iff", pre, &op, fails);
    let Some(((inc, out, l, ln, auto), ch)) = r.clone() else { return };
    let ch = &ch;
    check(inc == inc_exp, "enter_joint_gated: incoming", pre, &op, fails);
    check(out == *v, "enter_joint_gated: outgoing", pre, &op, fails);
    let l_kept: S = pre.l.iter().copied().filter(|id| {
        let t = last_change(cs, *id);
        t != Some(ConfChangeType::AddNode) && t != Some(ConfChangeType::RemoveNode)
    }).collect();
    check(l == u(&l_kept, &d(&learners_of(cs), v)), "enter_joint_gated: learners", pre, &op, fails);
    check(ln == i(&learners_of(cs), v), "enter_joint_gated: learners_next", pre, &op, fails);
    check(auto == auto_leave, "enter_joint_gated: auto_leave", pre, &op, fails);
    for id in IDS {
        let lc = last_change(cs, id);
        let lm = last_map(ch, id);
        let add_kind = lc == Some(ConfChangeType::AddNode) || lc == Some(ConfChangeType::AddLearnerNode);
        check((lm == Some(MapChangeType::Add)) == (!v.contains(&id) && (!pre.tr.contains(&id) || removed_in(cs, id)) && add_kind),
            "enter_joint_gated: Add iff", pre, &op, fails);
        if lm == Some(MapChangeType::Remove) {
            check(!v.contains(&id) && lc == Some(ConfChangeType::RemoveNode), "enter_joint_gated: Remove only", pre, &op, fails);
        }
        if pre.l.contains(&id) && lc == Some(ConfChangeType::RemoveNode) {
            check(lm == Some(MapChangeType::Remove), "enter_joint_gated: learner removed", pre, &op, fails);
        }
        if v.contains(&id) {
            check(lm.is_none(), "enter_joint_gated: old voter untouched", pre, &op, fails);
        }
    }
}

fn check_leave(pre: &View, r: &Res, fails: &mut Vec<Fail>) {
    let op = "leave_joint";
    check(r.is_some() == !pre.out.is_empty(), "leave_joint_gated: Ok iff", pre, op, fails);
    let Some(((inc, out, l, ln, auto), ch)) = r.clone() else { return };
    let ch = &ch;
    let l1 = u(&pre.l, &pre.ln);
    check(inc == pre.inc && out.is_empty() && l == l1 && ln.is_empty() && !auto, "leave_joint_gated: configuration", pre, op, fails);
    for (id, t) in ch.iter() {
        check(*t == MapChangeType::Remove && pre.out.contains(id) && !pre.inc.contains(id) && !l1.contains(id),
            "leave_joint_gated: Remove only", pre, op, fails);
    }
    for id in IDS {
        if pre.out.contains(&id) && !pre.inc.contains(&id) && !l1.contains(&id) {
            check(last_map(ch, id) == Some(MapChangeType::Remove), "leave_joint_gated: outgoing dropped", pre, op, fails);
        }
    }
}

fn batches(max: usize) -> Vec<Vec<ConfChangeSingle>> {
    let singles: Vec<ConfChangeSingle> = IDS.iter().flat_map(|id| TYS.iter().map(move |t| cc(*id, *t))).collect();
    let mut out = vec![vec![]];
    let mut layer = vec![vec![]];
    for _ in 0..max {
        let mut next = vec![];
        for b in &layer { for s in &singles { let mut b2: Vec<ConfChangeSingle> = b.clone(); b2.push(s.clone()); next.push(b2); } }
        out.extend(next.iter().cloned());
        layer = next;
    }
    out
}

/// A small deterministic PRNG (the harness's style).
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); self.0 >> 33 }
    fn below(&mut self, n: u64) -> u64 { if n == 0 { 0 } else { self.next() % n } }
}

fn obs(st: &MemStorage) -> (u64, u64, HardState) {
    (st.first_index().unwrap(), st.last_index().unwrap(), st.initial_state().unwrap().hard_state)
}

fn storage_main() -> usize {
    let mut fails: Vec<String> = vec![];
    let (mut n_compact, mut n_apply, mut n_snap) = (0usize, 0usize, 0usize);
    for seed in 0..400u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9e3779b97f4a7c15) | 1);
        let mut st = MemStorage::new_with_conf_state(ConfState::from((vec![1, 2, 3], vec![])));
        for step in 0..80 {
            let (first, last, hs) = obs(&st);
            let ctx = format!("seed {seed} step {step} first={first} last={last} hs=({},{},{})", hs.term, hs.vote, hs.commit);
            match rng.below(5) {
                0 => {
                    // append 1..4 entries after the last, terms non-decreasing from the last one
                    let lt = st.term(last).unwrap_or(0);
                    let k = 1 + rng.below(4);
                    let mut t = lt.max(1);
                    let mut ents = vec![];
                    for j in 0..k { t += rng.below(2); let mut e = Entry::default(); e.index = last + 1 + j; e.term = t; ents.push(e); }
                    st.wl().append(&ents).unwrap();
                }
                1 => {
                    // a hard state: commit within [first - 1, last], term at least the stored one
                    let lo = first - 1;
                    let commit = lo + rng.below(last - lo + 1);
                    let mut h = HardState::default();
                    h.term = hs.term + rng.below(2); h.vote = rng.below(4); h.commit = commit;
                    st.wl().set_hardstate(h);
                }
                2 => {
                    // compact(ci), ci <= last
                    n_compact += 1;
                    let ci = rng.below(last + 1);
                    let r = st.wl().compact(ci);
                    let (f2, l2, hs2) = obs(&st);
                    let want_first = if ci <= first { first } else { ci };
                    if r.is_err() { fails.push(format!("compact: Err ({ctx}, ci={ci})")); }
                    if f2 != want_first || l2 != last || hs2 != hs { fails.push(format!("compact: first/last/hs ({ctx}, ci={ci}) -> {f2} {l2}")); }
                }
                3 => {
                    // apply a snapshot at index i (term 0 at index 0)
                    n_apply += 1;
                    let i = rng.below(last + 4);
                    let term = if i == 0 { 0 } else { 1 + rng.below(hs.term + 2) };
                    let mut snap = Snapshot::default();
                    snap.mut_metadata().index = i;
                    snap.mut_metadata().term = term;
                    snap.mut_metadata().set_conf_state(ConfState::from((vec![1, 2, 3], vec![])));
                    let r = st.wl().apply_snapshot(snap);
                    let (f2, l2, hs2) = obs(&st);
                    if r.is_ok() != (first <= i) { fails.push(format!("apply_snapshot: Ok iff ({ctx}, i={i})")); }
                    if r.is_err() && (f2, l2, hs2.clone()) != (first, last, hs.clone()) { fails.push(format!("apply_snapshot: Err changed the store ({ctx}, i={i})")); }
                    if r.is_ok() {
                        if f2 != i + 1 || l2 != i { fails.push(format!("apply_snapshot: first/last ({ctx}, i={i}) -> {f2} {l2}")); }
                        if hs2.commit != i || hs2.term != hs.term.max(term) || hs2.vote != hs.vote {
                            fails.push(format!("apply_snapshot: hard state ({ctx}, i={i}, t={term}) -> ({},{},{})", hs2.term, hs2.vote, hs2.commit));
                        }
                    }
                }
                _ => {
                    // take a snapshot: the contract requires snapshot_index <= commit <= last and the
                    // commit's term still at hand (commit == snapshot_index or first <= commit; A13:
                    // raft-rs panics otherwise, a precondition this test found missing); the request
                    // index varies. The snapshot index is the stored term's position: term(i) Ok below first.
                    let snap_idx = (0..first).rev().find(|i| st.term(*i).is_ok()).unwrap_or(0);
                    if hs.commit > last || hs.commit < snap_idx || !(hs.commit == snap_idx || first <= hs.commit) { continue; }
                    n_snap += 1;
                    let req = rng.below(last + 3);
                    let conf = st.initial_state().unwrap().conf_state;
                    match st.snapshot(req, 2) {
                        Ok(s) => {
                            let m = s.get_metadata();
                            if m.index != hs.commit.max(req) { fails.push(format!("snapshot: index ({ctx}, req={req}) -> {}", m.index)); }
                            if hs.commit == 0 && m.term != 0 { fails.push(format!("snapshot: term at 0 ({ctx})")); }
                            if hs.commit >= 1 {
                                if let Ok(t) = st.term(hs.commit) { if m.term != t { fails.push(format!("snapshot: term ({ctx}) -> {} vs {t}", m.term)); } }
                            }
                            if *m.get_conf_state() != conf { fails.push(format!("snapshot: conf_state ({ctx})")); }
                        }
                        Err(e) => fails.push(format!("snapshot: unexpected Err {e:?} ({ctx})")),
                    }
                }
            }
        }
    }
    println!("storage: {n_compact} compactions, {n_apply} snapshots applied, {n_snap} taken, {} contract violations", fails.len());
    for f in fails.iter().take(5) { println!("  FAIL {f}"); }
    fails.len()
}

fn main() {
    let mut fails: Vec<Fail> = vec![];
    let add = {
        let t = ProgressTracker::new(256);
        let (_, ch) = Changer::new(&t).simple(&[cc(9, ConfChangeType::AddNode)]).unwrap();
        ch[0].1
    };
    // the stable starting points: each of nodes 1..=3 a voter, a learner or unknown, at least one voter
    let mut frontier: Vec<ProgressTracker> = vec![];
    for code in 0..27u32 {
        let roles: Vec<u32> = (0..3).map(|k| (code / 3u32.pow(k)) % 3).collect();
        if !roles.contains(&1) { continue; }
        let mut t = ProgressTracker::new(256);
        // voters first: raft-rs refuses a configuration with no voters
        for (want, ty) in [(1, ConfChangeType::AddNode), (2, ConfChangeType::AddLearnerNode)] {
            for (k, role) in roles.iter().enumerate() {
                if *role != want { continue; }
                let (cfg, ch) = Changer::new(&t).simple(&[cc(k as u64 + 1, ty)]).unwrap();
                t.apply_conf(cfg, ch, 10);
            }
        }
        frontier.push(t);
    }
    let all_batches = batches(MAX_BATCH);
    let mut seen: BTreeSet<View> = BTreeSet::new();
    let (mut n_calls, mut n_states) = (0usize, 0usize);
    for depth in 0..=DEPTH {
        let mut next: Vec<ProgressTracker> = vec![];
        for t in frontier.drain(..) {
            let pre = view(&t);
            if !seen.insert(pre.clone()) { continue; }
            n_states += 1;
            check(shape_ok(&pre), "conf_shape_ok on a reached state", &pre, "-", &mut fails);
            let expand = depth < DEPTH;
            for id in IDS { for ty in TYS {
                let c = cc(id, ty);
                let r = Changer::new(&t).simple(&[c.clone()]);
                n_calls += 1;
                check_simple(&pre, &c, &plain!(r, add), &mut fails);
                if let (true, Ok((cfg, ch))) = (expand, r) { let mut t2 = t.clone(); t2.apply_conf(cfg, ch, 10); next.push(t2); }
            } }
            for b in &all_batches { for auto_leave in [false, true] {
                let r = Changer::new(&t).enter_joint(auto_leave, b);
                n_calls += 1;
                check_enter(&pre, auto_leave, b, &plain!(r, add), &mut fails);
                if let (true, Ok((cfg, ch))) = (expand && b.len() <= 2, r) { let mut t2 = t.clone(); t2.apply_conf(cfg, ch, 10); next.push(t2); }
            } }
            let r = Changer::new(&t).leave_joint();
            n_calls += 1;
            check_leave(&pre, &plain!(r, add), &mut fails);
            if let (true, Ok((cfg, ch))) = (expand, r) { let mut t2 = t.clone(); t2.apply_conf(cfg, ch, 10); next.push(t2); }
        }
        frontier = next;
    }
    println!("changer: {n_states} configurations, {n_calls} calls, {} contract violations", fails.len());
    let mut kinds: BTreeSet<String> = BTreeSet::new();
    for f in &fails {
        let k = f.0.split(':').take(2).collect::<Vec<_>>().join(":");
        if kinds.insert(k) { println!("  FAIL {}", f.0); }
    }
    let storage_fails = storage_main();
    if !fails.is_empty() || storage_fails > 0 { std::process::exit(1); }
}
