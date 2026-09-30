//! Survey lead (not upstream): a proposal whose `pol_round` equals its own round.
//!
//! Tendermint (arXiv 1807.04938) line 36 fires on `<PROPOSAL, h, r, v, *>` plus 2f+1
//! prevotes for `(r, id(v))` while `step >= prevote`, whatever the proposal's valid round.
//! The Quint driver (`driver.qnt::handlePrevote`) takes the `ProposalAndPolkaPrevious`
//! branch only when `r < cs.round`, and otherwise the L36 branch.
//!
//! `mux.rs::multiplex_vote_threshold` checks `pol_round == threshold_round` before
//! `proposal_round == threshold_round`, with no `pol_round < proposal_round` guard. A
//! (Byzantine) proposal with `pol_round == round` therefore routes a current-round polka
//! to `ProposalAndPolkaPrevious`, which the state machine drops (`is_valid_pol_round`
//! fails), so the node neither precommits nor updates its valid value.

use malachitebft_core_types::{NilOrVal, Round, SignedProposal, SignedVote, Timeout, Validity};
use malachitebft_test::utils::validators::make_validators;
use malachitebft_test::{Address, Height, Proposal, Signature, TestContext, ValidatorSet, Value, Vote};

use arc_malachitebft_core_driver::{Driver, Input, Output};

fn prevote(addr: Address, round: Round, v: NilOrVal<malachitebft_test::ValueId>) -> Input<TestContext> {
    Input::Vote(SignedVote::new(
        Vote::new_prevote(Height::new(1), round, v, addr),
        Signature::test(),
    ))
}

/// Runs round 0 as a non-proposer that receives a valid proposal with the given
/// `pol_round`, times out on propose (prevotes nil), then sees prevotes for the value
/// from the three other validators. Returns all outputs produced by those three prevotes.
fn run(pol_round: Round) -> (Vec<Output<TestContext>>, Driver<TestContext>, Address) {
    let [(v1, _), (v2, _), (v3, _), (v4, _)] = make_validators([1, 1, 1, 1]);
    let proposer = v1.address;
    let me = v4.address;
    let vs = ValidatorSet::new(vec![v1.clone(), v2.clone(), v3.clone(), v4.clone()]);

    let mut driver = Driver::new(TestContext::new(), Height::new(1), vs, me, Default::default());
    let r0 = Round::new(0);
    let value = Value::new(9999);

    driver
        .process(Input::NewRound(Height::new(1), r0, proposer))
        .unwrap();

    let proposal = Proposal::new(Height::new(1), r0, value.clone(), pol_round, proposer);
    let out = driver
        .process(Input::Proposal(
            SignedProposal::new(proposal, Signature::test()),
            Validity::Valid,
        ))
        .unwrap();

    if pol_round.is_defined() {
        // vr >= r: the proposal is neither L22 nor L28, so the node waits.
        assert!(out.is_empty(), "unexpected outputs {out:?}");
        let out = driver
            .process(Input::TimeoutElapsed(Timeout::propose(r0)))
            .unwrap();
        assert!(
            out.iter().any(|o| matches!(o, Output::Vote(v) if v.value == NilOrVal::Nil)),
            "expected prevote nil after propose timeout, got {out:?}"
        );
        driver.process(prevote(me, r0, NilOrVal::Nil)).unwrap();
    } else {
        driver.process(prevote(me, r0, NilOrVal::Val(value.id()))).unwrap();
    }

    let mut last = Vec::new();
    for a in [v1.address, v2.address, v3.address] {
        last.extend(
            driver
                .process(prevote(a, r0, NilOrVal::Val(value.id())))
                .unwrap(),
        );
    }
    (last, driver, me)
}

#[test]
fn control_pol_round_nil_precommits_on_polka() {
    let (out, driver, me) = run(Round::Nil);
    assert!(
        out.iter().any(|o| matches!(o, Output::Vote(v)
            if v.validator_address == me && v.typ == malachitebft_core_types::VoteType::Precommit
               && matches!(v.value, NilOrVal::Val(_)))),
        "control: expected precommit(v), got {out:?}"
    );
    assert!(driver.round_state().locked.is_some());
}

/// Documents current behaviour: with pol_round == round the current-round polka is
/// dropped. Paper L36 and the Quint driver both require precommit(v) here.
#[test]
fn pol_round_equal_to_round_drops_current_polka() {
    let (out, driver, _me) = run(Round::new(0));
    // The only output is the prevote timer (PolkaAny at the second v-prevote); no precommit.
    assert!(
        !out.iter().any(|o| matches!(o, Output::Vote(_))),
        "expected the polka to be dropped (divergence from L36), got {out:?}"
    );
    assert_eq!(driver.step(), malachitebft_core_state_machine::state::Step::Prevote);
    assert!(driver.round_state().locked.is_none());
    assert!(
        driver.round_state().valid.is_none(),
        "L36/L42-43 would set validValue := v, validRound := 0"
    );
}
