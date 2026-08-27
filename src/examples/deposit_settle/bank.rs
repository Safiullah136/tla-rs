//! The implementation: deferred deposits racing a settlement sweep.
//!
//! `deposit` takes the money and owes the ack; `settle` may run BEFORE
//! the ack goes out -- it transfers the whole current balance (including
//! the un-acked deposit's) and clears it; `flush` sends the ack after.
//! One deposit action thus straddles a settlement: its `Add` sits before
//! the `Settle` entry, its `Send`/`Close` after. The serial story the
//! theorem recovers is "deposit first, then settlement" -- forced by the
//! data (the sweep DID include the money), with the ack bubbled left
//! across the settlement by the mover machinery.
//!
//! Instrumentation discipline unchanged: ghost lines are only ADDED.

use crate::examples::deposit_settle::log::*;
use crate::examples::deposit_settle::spec::*;
use vstd::multiset::*;
use vstd::prelude::*;

verus! {

pub enum WireMsg {
    Ack(u64),
    Transfer(u64),
}

pub open spec fn wire_view(m: WireMsg) -> BMsg {
    match m {
        WireMsg::Ack(a) => BMsg::Ack { amount: a as int },
        WireMsg::Transfer(a) => BMsg::Transfer { amount: a as int },
    }
}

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

pub struct SettleBank {
    pub balance: u64,
    /// The ack still owed (at most one deposit in flight).
    pub pending: Option<u64>,
    pub outbox: Vec<WireMsg>,
    pub log: Ghost<Seq<Entry>>,
    /// Next fresh group id.
    pub gnext: Ghost<int>,
    /// The open deposit's group id (meaningful when pending is Some).
    pub gopen: Ghost<int>,
}

impl SettleBank {
    pub open spec fn inv(self) -> bool {
        let l = self.log@;
        &&& self.gnext@ >= 0
        &&& self.balance as int == replay(l).balance
        &&& emitted(self.outbox@) == replay(l).sent
        &&& log_inv(l)
        &&& forall|g: int| #![trigger proj(l, g)]
            !(0 <= g < self.gnext@) ==> proj(l, g) == Seq::<Entry>::empty()
        &&& match self.pending {
            None => fully_closed(l),
            Some(v) => {
                &&& v > 0
                &&& 0 <= self.gopen@ < self.gnext@
                &&& proj(l, self.gopen@) == seq![Entry::Add(self.gopen@, v as int)]
                &&& forall|g: int| #![trigger group_closed(l, g)]
                    g != self.gopen@ && proj(l, g).len() > 0 ==> group_closed(l, g)
            },
        }
    }

    pub fn open_account() -> (b: SettleBank)
        ensures
            b.inv(),
            b.pending is None,
            b.balance == 0,
    {
        let b = SettleBank {
            balance: 0,
            pending: None,
            outbox: Vec::new(),
            log: Ghost(Seq::<Entry>::empty()),
            gnext: Ghost(0int),
            gopen: Ghost(0int),
        };
        proof {
            lemma_empty_log_inv();
            assert(emitted(b.outbox@) =~= Multiset::<BMsg>::empty());
        }
        b
    }

    /// First half of a deposit: the money lands, the ack is owed, the
    /// ghost group stays open across the return.
    pub fn deposit(&mut self, v: u64)
        requires
            old(self).inv(),
            old(self).pending is None,
            v > 0,
            old(self).balance + v <= u64::MAX,
        ensures
            self.inv(),
            self.pending == Some(v),
            self.balance == old(self).balance + v,
    {
        let ghost g = self.gnext@;
        let ghost l0 = self.log@;
        self.balance = self.balance + v;
        self.log = Ghost(self.log@.push(Entry::Add(g, v as int)));
        proof {
            lemma_push_non_close(l0, Entry::Add(g, v as int));
            assert(proj(l0, g) == Seq::<Entry>::empty());
            assert(proj(self.log@, g) =~= seq![Entry::Add(g, v as int)]);
        }
        self.gopen = Ghost(g);
        self.gnext = Ghost(g + 1);
        self.pending = Some(v);
        proof {
            let l1 = self.log@;
            assert forall|g2: int| #![auto]
                !(0 <= g2 < g + 1) implies proj(l1, g2) == Seq::<Entry>::empty() by {
                assert(proj(l1, g2) == proj(l0, g2));
            }
            assert forall|g2: int| #![auto]
                g2 != g && proj(l1, g2).len() > 0 implies group_closed(l1, g2) by {
                assert(proj(l1, g2) == proj(l0, g2));
                assert(group_closed(l0, g2));
            }
        }
    }

    /// The sweep: transfer out the WHOLE current balance -- including any
    /// un-acked deposit's money -- and clear it. Atomic in one call; may
    /// run while a deposit group is still open.
    pub fn settle(&mut self)
        requires
            old(self).inv(),
        ensures
            self.inv(),
            self.balance == 0,
            self.pending == old(self).pending,
    {
        let amt = self.balance;
        let ghost g = self.gnext@;
        let ghost l0 = self.log@;
        let ghost ob0 = self.outbox@;
        self.outbox.push(WireMsg::Transfer(amt));
        self.log = Ghost(self.log@.push(Entry::Settle(g, amt as int)));
        proof {
            lemma_push_non_close(l0, Entry::Settle(g, amt as int));
            lemma_emitted_push(ob0, WireMsg::Transfer(amt));
            assert(proj(l0, g) == Seq::<Entry>::empty());
            assert(proj(self.log@, g) =~= seq![Entry::Settle(g, amt as int)]);
        }
        let ghost l1 = self.log@;
        proof {
            lemma_push_close(l1, g, Label::Settle(amt as int));
        }
        self.log = Ghost(self.log@.push(Entry::Close(g, Label::Settle(amt as int))));
        self.balance = 0;
        self.gnext = Ghost(g + 1);
        proof {
            let l2 = self.log@;
            assert forall|g2: int| #![auto]
                !(0 <= g2 < g + 1) implies proj(l2, g2) == Seq::<Entry>::empty() by {
                assert(proj(l1, g2) == proj(l0, g2));
                assert(proj(l2, g2) == proj(l1, g2));
            }
            match self.pending {
                None => {
                    assert(fully_closed(l2)) by {
                        assert forall|g2: int| #![auto]
                            proj(l2, g2).len() > 0 implies group_closed(l2, g2) by {
                            if g2 != g {
                                assert(proj(l1, g2) == proj(l0, g2));
                                assert(proj(l2, g2) == proj(l1, g2));
                                assert(group_closed(l0, g2));
                            } else {
                                assert(group_closed(l2, g));
                            }
                        }
                    }
                },
                Some(_) => {
                    assert(proj(l1, self.gopen@) == proj(l0, self.gopen@));
                    assert(proj(l2, self.gopen@) == proj(l1, self.gopen@));
                    assert forall|g2: int| #![auto]
                        g2 != self.gopen@ && proj(l2, g2).len() > 0
                            implies group_closed(l2, g2) by {
                        if g2 != g {
                            assert(proj(l1, g2) == proj(l0, g2));
                            assert(proj(l2, g2) == proj(l1, g2));
                            assert(group_closed(l0, g2));
                        } else {
                            assert(group_closed(l2, g));
                        }
                    }
                },
            }
        }
    }

    /// Second half of the deposit: the ack finally goes out -- possibly
    /// AFTER a settlement already swept the money -- and the group closes.
    pub fn flush(&mut self)
        requires
            old(self).inv(),
        ensures
            self.inv(),
            self.pending is None,
            self.balance == old(self).balance,
            log_inv(self.log@),
            fully_closed(self.log@),
    {
        if let Some(v) = self.pending {
            let ghost g = self.gopen@;
            let ghost l0 = self.log@;
            let ghost ob0 = self.outbox@;
            self.outbox.push(WireMsg::Ack(v));
            self.log = Ghost(self.log@.push(Entry::Send(g, BMsg::Ack { amount: v as int })));
            proof {
                lemma_push_non_close(l0, Entry::Send(g, BMsg::Ack { amount: v as int }));
                lemma_emitted_push(ob0, WireMsg::Ack(v));
                assert(proj(self.log@, g) =~= seq![
                    Entry::Add(g, v as int),
                    Entry::Send(g, BMsg::Ack { amount: v as int }),
                ]);
            }
            let ghost l1 = self.log@;
            proof {
                lemma_push_close(l1, g, Label::Deposit(v as int));
            }
            self.log = Ghost(self.log@.push(Entry::Close(g, Label::Deposit(v as int))));
            self.pending = None;
            proof {
                let l2 = self.log@;
                assert forall|g2: int| #![auto]
                    !(0 <= g2 < self.gnext@) implies proj(l2, g2) == Seq::<Entry>::empty() by {
                    assert(proj(l1, g2) == proj(l0, g2));
                    assert(proj(l2, g2) == proj(l1, g2));
                }
                assert(fully_closed(l2)) by {
                    assert forall|g2: int| #![auto]
                        proj(l2, g2).len() > 0 implies group_closed(l2, g2) by {
                        if g2 != g {
                            assert(proj(l1, g2) == proj(l0, g2));
                            assert(proj(l2, g2) == proj(l1, g2));
                            assert(group_closed(l0, g2));
                        } else {
                            assert(group_closed(l2, g));
                        }
                    }
                }
            }
        }
    }
}

/// End to end: the sweep lands INSIDE the deposit's open group -- the
/// interleaving no order-free argument can explain -- and the theorem
/// serializes it: deposit first (its money was swept), settlement second,
/// the ack bubbled left across the sweep.
pub fn demo() {
    let mut b = SettleBank::open_account();
    b.deposit(5);
    b.settle();
    proof {
        // Mid-flight: the money is GONE (swept) while the ack is still
        // owed -- the deposit's group is provably open.
        assert(b.pending == Some(5u64));
        assert(!fully_closed(b.log@)) by {
            if fully_closed(b.log@) {
                assert(proj(b.log@, b.gopen@).len() > 0);
                assert(group_closed(b.log@, b.gopen@));
            }
        }
    }
    assert(b.balance == 0);
    b.flush();
    proof {
        theorem_log_refines(b.log@);
    }
    assert(reachable(replay(b.log@)));
    // The full-trajectory form: the interleaved execution is equivalent
    // to a serial history -- one state per action, ending at the real
    // final state. Interior states are LOGICAL time: they may never have
    // existed at any real moment.
    assert(is_behavior(serial_trace(b.log@)));
    assert(serial_trace(b.log@).last() == replay(b.log@));
    assert(b.balance == 0);
}

} // verus!
