//! [D0] The exchange protocol's invariants along a behavior, and its safety
//! theorem (Isabelle `alw_SafeGlobVacantUptoImpliesStickyNrec`): once a
//! worker's view is vacant up to a pointstamp, the records of the whole
//! system are and stay vacant up to it.
use vstd::prelude::*;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::order::*;
use crate::protocol::Timely::exchange::*;
use crate::protocol::Timely::exchange_inv::*;
use crate::protocol::Timely::exchange_mono::*;

verus! {

    /// A behavior: an initial configuration followed by `next` steps.
    pub open spec fn exchange_behavior<P>(po: PO<P>, b: Seq<EConfig<P>>) -> bool {
        &&& b.len() > 0
        &&& init_config(b[0])
        &&& forall|i: int| 0 <= i < b.len() - 1 ==> next(po, #[trigger] b[i], b[i + 1])
    }

    /// The inductive invariants of the exchange protocol, bundled.
    pub open spec fn exchange_invs<P>(po: PO<P>, c: EConfig<P>) -> bool {
        &&& c.shape_ok()
        &&& inv_caps_nonneg(c)
        &&& inv_pool_nonneg(c)
        &&& inv_record_count(c)
        &&& inv_justified_ii(po, c)
        &&& inv_info_jw_ii(po, c)
    }

    pub proof fn lemma_init_exchange_invs<P>(po: PO<P>, c: EConfig<P>)
        requires po.wf(), init_config(c),
        ensures exchange_invs(po, c),
    {
        lemma_init_caps_nonneg(c);
        lemma_init_record_count(c);
        lemma_init_justified_ii(po, c);
        lemma_init_info_jw_ii(po, c);
    }

    pub proof fn lemma_next_preserves_exchange_invs<P>(po: PO<P>, c0: EConfig<P>, c1: EConfig<P>)
        requires po.wf(), exchange_invs(po, c0), next(po, c0, c1),
        ensures exchange_invs(po, c1),
    {
        lemma_next_shape(po, c0, c1);
        lemma_next_preserves_caps_nonneg(po, c0, c1);
        lemma_next_preserves_record_count(po, c0, c1);
        lemma_next_preserves_justified_ii(po, c0, c1);
        lemma_next_preserves_info_jw_ii(po, c0, c1);
    }

    /// The invariants hold at every point of a behavior.
    pub proof fn lemma_exchange_invs_at<P>(po: PO<P>, b: Seq<EConfig<P>>, i: int)
        requires po.wf(), exchange_behavior(po, b), 0 <= i < b.len(),
        ensures exchange_invs(po, b[i]),
        decreases i,
    {
        if i == 0 {
            lemma_init_exchange_invs(po, b[0]);
        } else {
            lemma_exchange_invs_at(po, b, i - 1);
            lemma_next_preserves_exchange_invs(po, b[i - 1], b[i]);
        }
    }

    /// The derived invariants at a point: the records are non-negative, the
    /// incoming information is justified by them, and a vacant view means
    /// vacant records.
    pub proof fn lemma_exchange_derived_at<P>(po: PO<P>, b: Seq<EConfig<P>>, i: int)
        requires po.wf(), exchange_behavior(po, b), 0 <= i < b.len(),
        ensures
            inv_records_nonneg(b[i]),
            inv_justified_gii(po, b[i]),
            inv_glob_vacant_imp_records_vacant(po, b[i]),
            inv_glob_nonpos_eq_vacant(po, b[i]),
            inv_msg_in_glob(po, b[i]),
    {
        lemma_exchange_invs_at(po, b, i);
        lemma_records_nonneg(b[i]);
        lemma_justified_ii_implies_gii(po, b[i]);
        lemma_glob_vacant_imp_records_vacant(po, b[i]);
        lemma_glob_nonpos_eq_vacant(po, b[i]);
        lemma_invs_imp_msg_in_glob(po, b[i]);
    }

    /// Vacancy of the records is sticky along a behavior (`SafeRecordsMono`).
    pub proof fn lemma_records_vacant_sticky<P>(po: PO<P>, b: Seq<EConfig<P>>, i: int, j: int, t: P)
        requires po.wf(), exchange_behavior(po, b), 0 <= i <= j < b.len(), records_vacant_upto(po, b[i], t),
        ensures records_vacant_upto(po, b[j], t),
        decreases j - i,
    {
        if i < j {
            lemma_records_vacant_sticky(po, b, i, j - 1, t);
            lemma_exchange_invs_at(po, b, j - 1);
            lemma_next_preserves_records_vacant(po, b[j - 1], b[j], t);
        }
    }

    /// The exchange protocol's safety (Isabelle `SafeGlobVacantUptoImpliesStickyNrec`):
    /// if worker `q`'s view is vacant up to `t` at step `i`, the records are
    /// vacant up to `t` at every step from `i` on.
    pub proof fn theorem_exchange_safe<P>(po: PO<P>, b: Seq<EConfig<P>>, i: int, j: int, q: int, t: P)
        requires
            po.wf(), exchange_behavior(po, b), 0 <= i <= j < b.len(),
            0 <= q < b[i].n,
            vacant_upto(po, b[i].glob[q], t),
        ensures vacant_upto(po, records(b[j]), t),
    {
        lemma_exchange_derived_at(po, b, i);
        assert(vacant_upto(po, records(b[i]), t));
        lemma_records_vacant_sticky(po, b, i, j, t);
    }

}
