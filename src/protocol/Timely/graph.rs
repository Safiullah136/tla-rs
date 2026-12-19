//! [D0] The dataflow graph (Isabelle locales `graph` and
//! `dataflow_topology`, Graph.thy / Propagate.thy): locations `0..nl`, an
//! antichain of path summaries between any two locations, a monoid of
//! summaries with a partial order, and `results_in`, the action of a summary
//! on a timestamp. Paths are sequences of edges built from the end, so that
//! `path_sum` composes with `results_in` edge by edge.
//!
//! All of this is carried as a value (`Dataflow<T, S>`) with its laws in
//! `wf()`, the locale parameters and assumptions, as `PO<T>` is.
use vstd::prelude::*;
use crate::protocol::Timely::order::*;

verus! {

    /// The summaries: a partial order and a monoid (`'lbl :: {order, monoid_add}`).
    #[verifier::reject_recursive_types(S)]
    pub struct Summaries<S> {
        pub le: spec_fn(S, S) -> bool,
        pub zero: S,
        pub plus: spec_fn(S, S) -> S,
    }

    impl<S> Summaries<S> {
        pub open spec fn po(self) -> PO<S> {
            PO { le: self.le }
        }

        pub open spec fn le(self, a: S, b: S) -> bool {
            (self.le)(a, b)
        }

        pub open spec fn plus(self, a: S, b: S) -> S {
            (self.plus)(a, b)
        }

        /// The summaries are partially ordered.
        #[verifier::opaque]
        pub open spec fn order_law(self) -> bool {
            self.po().wf()
        }

        /// 0 is the least summary.
        #[verifier::opaque]
        pub open spec fn zero_le_law(self) -> bool {
            forall|s: S| #[trigger] (self.le)(self.zero, s)
        }

        /// `+` is monotone.
        #[verifier::opaque]
        pub open spec fn plus_mono_law(self) -> bool {
            forall|s1: S, s2: S, s3: S, s4: S| #[trigger] (self.le)(s1, s2) && #[trigger] (self.le)(s3, s4) ==> (self.le)((self.plus)(s1, s3), (self.plus)(s2, s4))
        }

        /// A monoid: 0 is neutral and `+` is associative.
        #[verifier::opaque]
        pub open spec fn monoid_law(self) -> bool {
            &&& forall|s: S| #[trigger] (self.plus)(s, self.zero) == s
            &&& forall|s: S| #[trigger] (self.plus)(self.zero, s) == s
            &&& forall|a: S, b: S, c: S| #[trigger] (self.plus)((self.plus)(a, b), c) == (self.plus)(a, (self.plus)(b, c))
        }

        /// The `graph` locale's assumptions on labels: a partial order, 0 the
        /// least element, `+` monotone, a monoid. Opaque laws, revealed where used.
        pub open spec fn wf(self) -> bool {
            &&& self.order_law()
            &&& self.zero_le_law()
            &&& self.plus_mono_law()
            &&& self.monoid_law()
        }
    }

    pub proof fn lemma_sle_refl_sm<S>(sm: Summaries<S>, s: S)
        requires sm.wf(),
        ensures (sm.le)(s, s),
    {
        reveal(Summaries::order_law);
        let po = sm.po();
        assert(po.wf());
        assert((po.le)(s, s));
        assert(po.le == sm.le);
    }

    pub proof fn lemma_sle_zero<S>(sm: Summaries<S>, s: S)
        requires sm.wf(),
        ensures (sm.le)(sm.zero, s),
    {
        reveal(Summaries::zero_le_law);
    }

    pub proof fn lemma_plus_zero<S>(sm: Summaries<S>, s: S)
        requires sm.wf(),
        ensures (sm.plus)(s, sm.zero) == s, (sm.plus)(sm.zero, s) == s,
    {
        reveal(Summaries::monoid_law);
    }

    pub proof fn lemma_plus_assoc<S>(sm: Summaries<S>, a: S, b: S, c: S)
        requires sm.wf(),
        ensures (sm.plus)((sm.plus)(a, b), c) == (sm.plus)(a, (sm.plus)(b, c)),
    {
        reveal(Summaries::monoid_law);
    }

    pub proof fn lemma_plus_mono<S>(sm: Summaries<S>, s1: S, s2: S, s3: S, s4: S)
        requires sm.wf(), (sm.le)(s1, s2), (sm.le)(s3, s4),
        ensures (sm.le)((sm.plus)(s1, s3), (sm.plus)(s2, s4)),
    {
        reveal(Summaries::plus_mono_law);
    }

    /// An edge of the graph: from a location, along a summary, to a location.
    pub struct Edge<S> {
        pub from: int,
        pub lbl: S,
        pub to: int,
    }

    /// The dataflow: `nl` locations, the summary antichain between any two,
    /// the timestamps' order and the action of summaries on them.
    #[verifier::reject_recursive_types(T)]
    #[verifier::reject_recursive_types(S)]
    pub struct Dataflow<T, S> {
        pub nl: int,
        pub summary: spec_fn(int, int) -> Set<S>,
        pub results_in: spec_fn(T, S) -> T,
        pub po: PO<T>,
        pub sm: Summaries<S>,
    }

    impl<T, S> Dataflow<T, S> {
        pub open spec fn summary(self, l1: int, l2: int) -> Set<S> {
            (self.summary)(l1, l2)
        }

        pub open spec fn results_in(self, t: T, s: S) -> T {
            (self.results_in)(t, s)
        }

        pub open spec fn loc_ok(self, l: int) -> bool {
            0 <= l < self.nl
        }

        /// No self edges.
        #[verifier::opaque]
        pub open spec fn no_self_edge_law(self) -> bool {
            forall|l: int| #[trigger] (self.summary)(l, l) =~= Set::<S>::empty()
        }

        /// `results_in t 0 = t`.
        #[verifier::opaque]
        pub open spec fn results_in_zero_law(self) -> bool {
            forall|t: T| #[trigger] (self.results_in)(t, self.sm.zero) == t
        }

        /// `results_in` is monotone in both arguments.
        #[verifier::opaque]
        pub open spec fn results_in_mono_law(self) -> bool {
            forall|t1: T, t2: T, s1: S, s2: S|
                #[trigger] (self.po.le)(t1, t2) && #[trigger] (self.sm.le)(s1, s2)
                ==> (self.po.le)((self.results_in)(t1, s1), (self.results_in)(t2, s2))
        }

        /// `followed_by_summary`: summaries compose.
        #[verifier::opaque]
        pub open spec fn results_in_compose_law(self) -> bool {
            forall|t: T, s1: S, s2: S|
                #[trigger] (self.results_in)((self.results_in)(t, s1), s2) == (self.results_in)(t, (self.sm.plus)(s1, s2))
        }

        /// The `dataflow_topology` locale's assumptions (without
        /// `no_zero_cycle`, which only the combined protocol needs). The laws
        /// are opaque so that a proof reveals only the ones it uses.
        pub open spec fn wf(self) -> bool {
            &&& self.nl > 0
            &&& self.po.wf()
            &&& self.sm.wf()
            &&& self.no_self_edge_law()
            &&& self.results_in_zero_law()
            &&& self.results_in_mono_law()
            &&& self.results_in_compose_law()
        }

        /// A proper cycle strictly advances every timestamp (`no_zero_cycle`).
        pub open spec fn no_zero_cycle(self) -> bool {
            forall|l: int, xs: Seq<Edge<S>>, t: T|
                #[trigger] path(self, l, l, xs) && xs.len() > 0 ==> self.po.lt(t, #[trigger] (self.results_in)(t, path_sum(self, xs)))
        }
    }

    /// Monotonicity of `results_in` in each argument alone.
    /// The summaries' order is reflexive (through `Summaries::po`).
    pub proof fn lemma_sle_refl<T, S>(g: Dataflow<T, S>, s: S)
        requires g.sm.wf(),
        ensures (g.sm.le)(s, s),
    {
        lemma_sle_refl_sm(g.sm, s);
    }

    pub proof fn lemma_results_in_mono_t<T, S>(g: Dataflow<T, S>, t1: T, t2: T, s: S)
        requires g.wf(), g.po.le(t1, t2),
        ensures g.po.le(g.results_in(t1, s), g.results_in(t2, s)),
    {
        reveal(Dataflow::results_in_mono_law);
        lemma_sle_refl(g, s);
        assert((g.po.le)(t1, t2) && (g.sm.le)(s, s));
    }

    pub proof fn lemma_results_in_mono_s<T, S>(g: Dataflow<T, S>, t: T, s1: S, s2: S)
        requires g.wf(), g.sm.le(s1, s2),
        ensures g.po.le(g.results_in(t, s1), g.results_in(t, s2)),
    {
        reveal(Dataflow::results_in_mono_law);
        assert((g.po.le)(t, t));
        assert((g.po.le)(t, t) && (g.sm.le)(s1, s2));
    }

    pub proof fn lemma_results_in_zero<T, S>(g: Dataflow<T, S>, t: T)
        requires g.wf(),
        ensures g.results_in(t, g.sm.zero) == t,
    {
        reveal(Dataflow::results_in_zero_law);
    }

    pub proof fn lemma_results_in_compose<T, S>(g: Dataflow<T, S>, t: T, s1: S, s2: S)
        requires g.wf(),
        ensures g.results_in(g.results_in(t, s1), s2) == g.results_in(t, g.sm.plus(s1, s2)),
    {
        reveal(Dataflow::results_in_compose_law);
    }

    pub proof fn lemma_no_self_edge<T, S>(g: Dataflow<T, S>, l: int)
        requires g.wf(),
        ensures g.summary(l, l) =~= Set::<S>::empty(),
    {
        reveal(Dataflow::no_self_edge_law);
    }

    /// Timestamps never move backwards along a summary (`le_plus`, `zero_le`).
    pub proof fn lemma_results_in_ge<T, S>(g: Dataflow<T, S>, t: T, s: S)
        requires g.wf(),
        ensures g.po.le(t, g.results_in(t, s)),
    {
        lemma_sle_zero(g.sm, s);
        lemma_results_in_mono_s(g, t, g.sm.zero, s);
        lemma_results_in_zero(g, t);
    }

    // -----------------------------------------------------------------
    // Paths
    // -----------------------------------------------------------------

    /// `path g l1 l2 xs`: `xs` is a walk from `l1` to `l2` along edges of
    /// the graph, built from the end (Isabelle `path.path` appends).
    pub open spec fn path<T, S>(g: Dataflow<T, S>, l1: int, l2: int, xs: Seq<Edge<S>>) -> bool
        decreases xs.len(),
    {
        if xs.len() == 0 {
            l1 == l2 && g.loc_ok(l1)
        } else {
            let e = xs.last();
            &&& e.to == l2
            &&& g.loc_ok(e.from)
            &&& g.loc_ok(e.to)
            &&& g.summary(e.from, e.to).contains(e.lbl)
            &&& path(g, l1, e.from, xs.drop_last())
        }
    }

    /// The summary of a path: the labels added up in path order (`sum_path_weights`).
    pub open spec fn path_sum<T, S>(g: Dataflow<T, S>, xs: Seq<Edge<S>>) -> S
        decreases xs.len(),
    {
        if xs.len() == 0 { g.sm.zero } else { g.sm.plus(path_sum(g, xs.drop_last()), xs.last().lbl) }
    }

    /// `s` is the summary of some path from `l1` to `l2` (the members of
    /// Isabelle's `path_summary`, without the restriction to minimal ones:
    /// `results_in` is monotone in the summary, so the safety statements
    /// over all path sums are the stronger ones).
    pub open spec fn is_path_sum<T, S>(g: Dataflow<T, S>, l1: int, l2: int, s: S) -> bool {
        exists|xs: Seq<Edge<S>>| #[trigger] path(g, l1, l2, xs) && s == path_sum(g, xs)
    }

    pub proof fn lemma_path_empty<T, S>(g: Dataflow<T, S>, l: int)
        requires g.loc_ok(l),
        ensures path(g, l, l, Seq::<Edge<S>>::empty()), is_path_sum(g, l, l, g.sm.zero),
    {
        assert(path(g, l, l, Seq::<Edge<S>>::empty()));
        assert(path_sum(g, Seq::<Edge<S>>::empty()) == g.sm.zero);
    }

    pub proof fn lemma_path_locs<T, S>(g: Dataflow<T, S>, l1: int, l2: int, xs: Seq<Edge<S>>)
        requires path(g, l1, l2, xs),
        ensures g.loc_ok(l1), g.loc_ok(l2),
        decreases xs.len(),
    {
        if xs.len() > 0 {
            lemma_path_locs(g, l1, xs.last().from, xs.drop_last());
        }
    }

    /// Extending a path by one edge at its end.
    pub proof fn lemma_path_push<T, S>(g: Dataflow<T, S>, l1: int, l2: int, xs: Seq<Edge<S>>, e: Edge<S>)
        requires path(g, l1, l2, xs), e.from == l2, g.loc_ok(e.to), g.summary(e.from, e.to).contains(e.lbl),
        ensures
            path(g, l1, e.to, xs.push(e)),
            path_sum(g, xs.push(e)) == g.sm.plus(path_sum(g, xs), e.lbl),
    {
        lemma_path_locs(g, l1, l2, xs);
        assert(xs.push(e).drop_last() =~= xs);
        assert(xs.push(e).last() == e);
    }

    /// Following a path then one more edge is `results_in` edge by edge.
    pub proof fn lemma_results_in_push<T, S>(g: Dataflow<T, S>, t: T, xs: Seq<Edge<S>>, e: Edge<S>)
        requires g.wf(),
        ensures g.results_in(t, path_sum(g, xs.push(e))) == g.results_in(g.results_in(t, path_sum(g, xs)), e.lbl),
    {
        assert(xs.push(e).drop_last() =~= xs);
        assert(xs.push(e).last() == e);
        lemma_results_in_compose(g, t, path_sum(g, xs), e.lbl);
    }

    /// Paths compose (`path_trans`), with summaries adding up.
    pub proof fn lemma_path_trans<T, S>(g: Dataflow<T, S>, l1: int, l2: int, l3: int, xs: Seq<Edge<S>>, ys: Seq<Edge<S>>)
        requires g.wf(), path(g, l1, l2, xs), path(g, l2, l3, ys),
        ensures
            path(g, l1, l3, xs + ys),
            path_sum(g, xs + ys) == g.sm.plus(path_sum(g, xs), path_sum(g, ys)),
        decreases ys.len(),
    {
        if ys.len() == 0 {
            assert(xs + ys =~= xs);
            lemma_plus_zero(g.sm, path_sum(g, xs));
        } else {
            let e = ys.last();
            let ys0 = ys.drop_last();
            lemma_path_trans(g, l1, l2, e.from, xs, ys0);
            assert(xs + ys =~= (xs + ys0).push(e));
            lemma_path_push(g, l1, e.from, xs + ys0, e);
            lemma_path_push(g, l2, e.from, ys0, e);
            assert(ys0.push(e) =~= ys);
            // associativity: (sx + sy0) + e == sx + (sy0 + e)
            lemma_plus_assoc(g.sm, path_sum(g, xs), path_sum(g, ys0), e.lbl);
        }
    }

    /// Path sums compose: `is_path_sum` is transitive up to `plus`.
    pub proof fn lemma_is_path_sum_trans<T, S>(g: Dataflow<T, S>, l1: int, l2: int, l3: int, s1: S, s2: S)
        requires g.wf(), is_path_sum(g, l1, l2, s1), is_path_sum(g, l2, l3, s2),
        ensures is_path_sum(g, l1, l3, g.sm.plus(s1, s2)),
    {
        let xs = choose|xs: Seq<Edge<S>>| #[trigger] path(g, l1, l2, xs) && s1 == path_sum(g, xs);
        let ys = choose|ys: Seq<Edge<S>>| #[trigger] path(g, l2, l3, ys) && s2 == path_sum(g, ys);
        lemma_path_trans(g, l1, l2, l3, xs, ys);
    }

}
