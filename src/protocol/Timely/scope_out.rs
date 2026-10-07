//! [D7 step 2] The scope's output report, at the model (`roadmap.md` §3.3.3): a worker's view of
//! the pointstamps, read through a complete table of summaries to the scope's outputs, lower-bounds
//! where every record not at a scope output can surface at an output.
//!
//! The scope reports, per worker, the frontier of `{ results_in(u, s) : u in the frontier of the
//! worker's pointstamps at a location l, s a summary the table lists from l to the output }`
//! (`propagate_all`'s `output_changes`, then `output_capabilities`). The lemma here is the model
//! half of why that report is safe: the witness `(l2, u2, s2)` it gives is one of the report's
//! entries, and the port's coupling (the tracker's output side) turns it into a positive count.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::graph::*;
use crate::protocol::Timely::exchange::*;
use crate::protocol::Timely::exchange_ext::*;
use crate::protocol::Timely::combined::*;
use crate::protocol::Timely::combined_ext::*;

verus! {

    /// A table `sum_to(l, o)` of summaries from location `l` to the scope's output `o` (at
    /// location `oloc(o)`) is complete for the locations `not_out` when every path summary from
    /// such a location to the output is at or above a listed one.
    pub open spec fn sum_complete<T, S>(
        g: Dataflow<T, S>, sum_to: spec_fn(int, int) -> Set<S>, oloc: spec_fn(int) -> int, not_out: spec_fn(int) -> bool, nout: int,
    ) -> bool {
        forall|l: int, o: int, s: S| #[trigger] is_path_sum(g, l, oloc(o), s) && not_out(l) && 0 <= o < nout
            ==> exists|s2: S| #[trigger] sum_to(l, o).contains(s2) && g.sm.le(s2, s)
    }

    /// THE MODEL HALF OF THE SCOPE'S OUTPUT SAFETY: for every worker `q` (initialized or not: its
    /// pointstamps are its view of the records) and every record `(l, u)` not at a scope output,
    /// every path from `l` to output `o` with summary `s` meets a pointstamp frontier element `u2`
    /// at some location `l2` and a summary `s2` the table lists from `l2` to `o` such that
    /// `results_in(u2, s2) ≤ results_in(u, s)`.
    pub proof fn lemma_scope_out<T, S>(
        g: Dataflow<T, S>, e: Ext<(int, T)>, c: CConfig<T>, q: int,
        sum_to: spec_fn(int, int) -> Set<S>, oloc: spec_fn(int) -> int, not_out: spec_fn(int) -> bool, nout: int,
        l: int, u: T, o: int, s: S,
    )
        requires
            g.wf(), g.no_zero_cycle(), e.wf(cri_po(g)), c_invs_ext(g, e, c), 0 <= q < c.exch.n,
            records(c.exch).zcount((l, u)) > 0, !e.is_tgt((l, u)),
            is_path_sum(g, l, oloc(o), s),
            forall|x: (int, T)| !(#[trigger] e.is_tgt(x)) ==> not_out(x.0),
            sum_complete(g, sum_to, oloc, not_out, nout), 0 <= o < nout,
        ensures
            exists|l2: int, u2: T, s2: S| #[trigger] frontier(g.po, c.prop[q].pts[l2]).contains(u2) && #[trigger] sum_to(l2, o).contains(s2)
                && g.po.le(g.results_in(u2, s2), g.results_in(u, s)) && g.loc_ok(l2) && not_out(l2),
    {
        let po = cri_po(g);
        lemma_cri_wf(g);
        lemma_glob_nonpos_imp_records_nt_nonpos_ext(po, e, c.exch);
        let x = (l, u);
        let xs0 = choose|xs: Seq<Edge<S>>| #[trigger] path(g, l, oloc(o), xs) && s == path_sum(g, xs);
        lemma_path_locs(g, l, oloc(o), xs0);
        // q's view has a positive entry at or below x (the vacancy chain, as for safety)
        assert(po.le(x, x));
        lemma_zcount_records_nt(e, c.exch, x);
        assert(records_nt(e, c.exch).zcount(x) > 0);
        assert(!nonpos_upto(po, c.exch.glob[q], x));
        let y = choose|y: (int, T)| #[trigger] po.le(y, x) && !(c.exch.glob[q].zcount(y) <= 0);
        // that entry is not at a scope output (the views are zero there), so the table covers it
        assert(!e.is_tgt(y));
        assert(not_out(y.0));
        assert(cri_le(g, y, x));
        lemma_cri_path(g, y, l, u);
        let s0 = choose|s0: S| #[trigger] is_path_sum(g, y.0, l, s0) && g.po.le(g.results_in(y.1, s0), u);
        let ys = choose|ys: Seq<Edge<S>>| #[trigger] path(g, y.0, l, ys) && s0 == path_sum(g, ys);
        lemma_path_locs(g, y.0, l, ys);
        // the pointstamps hold it, so their frontier has an element at or below it
        assert(c.prop[q].pts[y.0].zcount(y.1) > 0);
        lemma_frontier_below(g.po, c.prop[q].pts[y.0], y.1);
        let u2 = choose|z: T| #[trigger] frontier(g.po, c.prop[q].pts[y.0]).contains(z) && g.po.le(z, y.1);
        // the path y.0 -> l -> output has a listed summary below its sum
        lemma_is_path_sum_trans(g, y.0, l, oloc(o), s0, s);
        let s3 = g.sm.plus(s0, s);
        assert(is_path_sum(g, y.0, oloc(o), s3) && not_out(y.0) && 0 <= o < nout);
        let s2 = choose|s2: S| #[trigger] sum_to(y.0, o).contains(s2) && g.sm.le(s2, s3);
        // results_in(u2, s2) <= results_in(u2, s3) <= results_in(y.1, s3) = results_in(results_in(y.1, s0), s) <= results_in(u, s)
        lemma_results_in_mono_s(g, u2, s2, s3);
        lemma_results_in_mono_t(g, u2, y.1, s3);
        lemma_results_in_compose(g, y.1, s0, s);
        lemma_results_in_mono_t(g, g.results_in(y.1, s0), u, s);
        let r1 = g.results_in(u2, s2);
        let r2 = g.results_in(u2, s3);
        let r3 = g.results_in(y.1, s3);
        let r4 = g.results_in(u, s);
        assert((g.po.le)(r1, r2) && (g.po.le)(r2, r3));
        assert(g.po.le(r1, r3));
        assert((g.po.le)(r1, r3) && (g.po.le)(r3, r4));
        assert(g.po.le(r1, r4));
        assert(frontier(g.po, c.prop[q].pts[y.0]).contains(u2) && sum_to(y.0, o).contains(s2) && g.po.le(r1, r4) && g.loc_ok(y.0) && not_out(y.0));
    }

}
