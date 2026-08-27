//! The batch implementation: several deposits in flight at once, their
//! ghost-log groups genuinely interleaved.
//!
//! `deposit(v)` takes the money and prints the Intent immediately (the
//! shape direct refinement provably cannot handle, per
//! `deposit/no_direct.rs` -- a fortiori here); the receipt is owed.
//! Called repeatedly, the owed receipts pile up in `pending`. `flush`
//! settles them all: one Receipt and one `Close` per owed deposit --
//! one call closing N interleaved groups.
//!
//! Group bookkeeping: groups are numbered in deposit order; `gbase`
//! counts the groups already closed, so `pending[i]`'s group is
//! `gbase + i`. The invariant tracks, per open group, its accumulated
//! net delta and emissions (the segment-in-progress, read off the log by
//! projection) -- the same debt bookkeeping as the single-flight
//! example, one instance per in-flight action.
//!
//! Instrumentation discipline unchanged: ghost lines are only ADDED next
//! to the real statements.

use crate::examples::deposit_batch::log::*;
use crate::examples::deposit_batch::spec::*;
use vstd::multiset::*;
use vstd::prelude::*;

verus! {

/// Concrete wire format.
pub enum WireMsg {
    Intent(u64),
    Receipt(u64),
}

pub open spec fn wire_view(m: WireMsg) -> BMsg {
    match m {
        WireMsg::Intent(a) => BMsg::Intent { amount: a as int },
        WireMsg::Receipt(a) => BMsg::Receipt { amount: a as int },
    }
}

/// The multiset of messages actually emitted.
pub open spec fn emitted(outbox: Seq<WireMsg>) -> Multiset<BMsg>
    decreases outbox.len(),
{
    if outbox.len() == 0 {
        Multiset::<BMsg>::empty()
    } else {
        emitted(outbox.drop_last()).insert(wire_view(outbox.last()))
    }
}

pub proof fn lemma_emitted_push(outbox: Seq<WireMsg>, m: WireMsg)
    ensures
        emitted(outbox.push(m)) == emitted(outbox).insert(wire_view(m)),
{
    assert(outbox.push(m).drop_last() =~= outbox);
}

/// The per-open-group debt: the projection so far is the first half of an
/// `LDeposit(v)` -- balance advanced by v, Intent out, no Close yet.
pub open spec fn open_group_ok(l: Seq<Entry>, g: int, v: u64) -> bool {
    &&& v > 0
    &&& no_close(proj(l, g))
    &&& net_delta(proj(l, g)) == v as int
    &&& sends(proj(l, g)) == Multiset::<BMsg>::empty()
        .insert(BMsg::Intent { amount: v as int })
}

pub struct BatchBank {
    pub balance: u64,
    /// Amounts whose receipts are still owed, in deposit order.
    /// `pending[i]`'s ghost-log group is `gbase + i`.
    pub pending: Vec<u64>,
    pub outbox: Vec<WireMsg>,
    /// The instrumentation: group-tagged deltas, sends, closes.
    pub log: Ghost<Seq<Entry>>,
    /// Number of groups already closed (groups `0 .. gbase`).
    pub gbase: Ghost<int>,
}

impl BatchBank {
    pub open spec fn inv(self) -> bool {
        let l = self.log@;
        let base = self.gbase@;
        let np = self.pending@.len() as int;
        &&& base >= 0
        &&& self.balance as int == replay(l).balance          // coupling: balance
        &&& emitted(self.outbox@) == replay(l).sent           // coupling: outbox
        &&& log_inv(l)                                        // closed groups refine
        &&& forall|g: int| #![trigger group_closed(l, g)] 0 <= g < base ==> group_closed(l, g)
        &&& forall|i: int| #![trigger self.pending@[i]]
            0 <= i < np ==> open_group_ok(l, base + i, self.pending@[i])
        &&& forall|g: int| #![trigger proj(l, g)]
            !(0 <= g < base + np) ==> proj(l, g) == Seq::<Entry>::empty()
    }

    pub fn open_account() -> (b: BatchBank)
        ensures
            b.inv(),
            b.pending@.len() == 0,
            b.balance == 0,
    {
        let b = BatchBank {
            balance: 0,
            pending: Vec::new(),
            outbox: Vec::new(),
            log: Ghost(Seq::<Entry>::empty()),
            gbase: Ghost(0int),
        };
        proof {
            lemma_empty_log_inv();
            assert(emitted(b.outbox@) =~= Multiset::<BMsg>::empty());
        }
        b
    }

    /// Opens a FRESH group while any number of earlier groups are still
    /// in flight: balance delta, Intent on the wire, receipt owed.
    pub fn deposit(&mut self, v: u64)
        requires
            old(self).inv(),
            v > 0,
            old(self).balance + v <= u64::MAX,
        ensures
            self.inv(),
            self.balance == old(self).balance + v,
            self.pending@ == old(self).pending@.push(v),
    {
        let ghost base = self.gbase@;
        let ghost np = self.pending@.len() as int;
        let ghost g = base + np;
        let ghost l0 = self.log@;
        let ghost ob0 = self.outbox@;

        self.balance = self.balance + v;
        self.log = Ghost(self.log@.push(Entry::Add(g, v as int)));
        proof {
            lemma_push_non_close(l0, Entry::Add(g, v as int));
        }
        let ghost l1 = self.log@;
        self.outbox.push(WireMsg::Intent(v));
        self.log = Ghost(self.log@.push(Entry::Send(g, BMsg::Intent { amount: v as int })));
        proof {
            lemma_push_non_close(l1, Entry::Send(g, BMsg::Intent { amount: v as int }));
            lemma_emitted_push(ob0, WireMsg::Intent(v));
        }
        self.pending.push(v);

        proof {
            let l2 = self.log@;
            // The fresh group started from an empty projection.
            assert(proj(l0, g) == Seq::<Entry>::empty());
            assert(open_group_ok(l2, g, v));
            // Every other group's projection is untouched by both pushes.
            assert forall|i: int| #![auto]
                0 <= i < np + 1 implies open_group_ok(l2, base + i, self.pending@[i]) by {
                if i < np {
                    assert(self.pending@[i] == old(self).pending@[i]);
                    assert(open_group_ok(l0, base + i, old(self).pending@[i]));
                    assert(proj(l1, base + i) == proj(l0, base + i));
                    assert(proj(l2, base + i) == proj(l1, base + i));
                }
            }
            assert forall|g2: int| #![auto]
                0 <= g2 < base implies group_closed(l2, g2) by {
                assert(group_closed(l0, g2));
                assert(proj(l1, g2) == proj(l0, g2));
                assert(proj(l2, g2) == proj(l1, g2));
            }
            assert forall|g2: int| #![auto]
                !(0 <= g2 < base + np + 1) implies proj(l2, g2) == Seq::<Entry>::empty() by {
                assert(proj(l1, g2) == proj(l0, g2));
                assert(proj(l2, g2) == proj(l1, g2));
            }
        }
    }

    /// Settles every owed receipt: one call, N interleaved groups closed.
    /// Per iteration the code owes the same single proof as the
    /// single-flight example -- this group's accumulated effect is one
    /// `LDeposit` -- plus the loop invariant carrying the split between
    /// groups already settled and groups still open.
    pub fn flush(&mut self)
        requires
            old(self).inv(),
        ensures
            self.inv(),
            self.pending@.len() == 0,
            self.balance == old(self).balance,
            log_inv(self.log@),
            fully_closed(self.log@),
    {
        let ghost base = self.gbase@;
        let ghost pend0 = self.pending@;
        let ghost b0 = self.balance;
        let n = self.pending.len();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == self.pending@.len(),
                self.pending@ == pend0,
                self.gbase@ == base,
                base >= 0,
                self.balance == b0,
                self.balance as int == replay(self.log@).balance,
                emitted(self.outbox@) == replay(self.log@).sent,
                log_inv(self.log@),
                forall|g: int| #![trigger group_closed(self.log@, g)]
                    0 <= g < base + i ==> group_closed(self.log@, g),
                forall|j: int| #![trigger pend0[j]]
                    i <= j < n ==> open_group_ok(self.log@, base + j, pend0[j]),
                forall|g: int| #![trigger proj(self.log@, g)]
                    !(0 <= g < base + n) ==> proj(self.log@, g) == Seq::<Entry>::empty(),
            decreases n - i,
        {
            let v = self.pending[i];
            let ghost g = base + i as int;
            let ghost l0 = self.log@;
            let ghost ob0 = self.outbox@;
            proof {
                assert(v == pend0[i as int]);
                assert(open_group_ok(l0, base + i as int, pend0[i as int]));
                assert(open_group_ok(l0, g, v));
            }

            self.outbox.push(WireMsg::Receipt(v));
            self.log = Ghost(self.log@.push(Entry::Send(g, BMsg::Receipt { amount: v as int })));
            proof {
                lemma_push_non_close(l0, Entry::Send(g, BMsg::Receipt { amount: v as int }));
                lemma_emitted_push(ob0, WireMsg::Receipt(v));
            }
            let ghost l1 = self.log@;
            proof {
                // The one real obligation: this group's accumulated
                // effect is one LDeposit(v).
                lemma_push_close(l1, g, v as int);
            }
            self.log = Ghost(self.log@.push(Entry::Close(g, v as int)));

            proof {
                let l2 = self.log@;
                assert forall|g2: int| #![auto]
                    0 <= g2 < base + i + 1 implies group_closed(l2, g2) by {
                    if g2 != g {
                        assert(group_closed(l0, g2));
                        assert(proj(l1, g2) == proj(l0, g2));
                        assert(proj(l2, g2) == proj(l1, g2));
                    }
                }
                assert forall|j: int| #![auto]
                    i + 1 <= j < n implies open_group_ok(l2, base + j, pend0[j]) by {
                    assert(open_group_ok(l0, base + j, pend0[j]));
                    assert(proj(l1, base + j) == proj(l0, base + j));
                    assert(proj(l2, base + j) == proj(l1, base + j));
                }
                assert forall|g2: int| #![auto]
                    !(0 <= g2 < base + n) implies proj(l2, g2) == Seq::<Entry>::empty() by {
                    assert(proj(l1, g2) == proj(l0, g2));
                    assert(proj(l2, g2) == proj(l1, g2));
                }
            }
            i += 1;
        }

        self.pending = Vec::new();
        self.gbase = Ghost(base + n as int);

        proof {
            let l = self.log@;
            assert forall|g2: int| #![auto]
                !(0 <= g2 < base + n) implies proj(l, g2) == Seq::<Entry>::empty() by {
            }
            assert(fully_closed(l)) by {
                assert forall|g2: int| #![auto]
                    proj(l, g2).len() > 0 implies group_closed(l, g2) by {
                    if !(0 <= g2 < base + n) {
                        assert(proj(l, g2) == Seq::<Entry>::empty());
                        assert(false);
                    }
                }
            }
        }
    }
}

/// End to end: two deposits IN FLIGHT AT ONCE -- their groups' entries
/// interleaved in the log, both open across call boundaries with their
/// Intents already on the wire -- then one flush closes both, and the
/// serialization theorem delivers spec-level reachability.
pub fn demo() {
    let mut b = BatchBank::open_account();
    b.deposit(5);
    b.deposit(3);
    proof {
        // Mid-flight: the first group is provably still open (its net
        // delta is 5, so its projection is non-empty, yet it has no
        // Close), so the log is not fully closed.
        let l = b.log@;
        let g = b.gbase@;
        assert(b.pending@[0] == 5);
        assert(open_group_ok(l, g + 0, b.pending@[0]));
        assert(open_group_ok(l, g, 5));
        assert(proj(l, g).len() > 0) by {
            if proj(l, g).len() == 0 {
                assert(net_delta(proj(l, g)) == 0);
            }
        }
        assert(!group_closed(l, g));
        assert(!fully_closed(l)) by {
            if fully_closed(l) {
                assert(group_closed(l, g));
            }
        }
    }
    b.flush();
    proof {
        theorem_log_refines(b.log@);
    }
    assert(reachable(replay(b.log@)));
    assert(b.balance == 8);
}

} // verus!
