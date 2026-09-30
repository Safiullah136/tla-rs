//! Survey lead (not upstream): votes are bounded by `MAX_FUTURE_ROUND_LOOKAHEAD`
//! (handle/vote.rs), but proposals are not. A single validator that is the proposer of
//! some future rounds can send one signed proposal per such round, arbitrarily far
//! ahead; each passes `verify_signed_proposal` (right proposer, valid signature), is
//! stored in the full-proposal keeper and appended to the WAL. The per-(height, round)
//! cap (`MAX_PROPOSALS_PER_ROUND`) bounds each round, not the number of rounds.

use arc_malachitebft_core_consensus::{
    process, Effect, Error, Input, Params, Resumable, Resume, State, ValuePayload,
};
use malachitebft_core_types::{Round, SignedProposal};
use malachitebft_metrics::Metrics;
use malachitebft_test::utils::validators::make_validators;
use malachitebft_test::{
    Address, Height, Proposal, Signature, TestContext, Validator, ValidatorSet, Value,
};

#[test]
fn far_future_proposals_are_all_walled() {
    let validators: Vec<Validator> = make_validators([1, 1, 1, 1])
        .into_iter()
        .map(|(v, _)| v)
        .collect();
    let vs = ValidatorSet::new(validators.clone());
    let ctx = TestContext::new();
    let h = Height::new(1);

    let byz = validators[1].address;
    let me: Address = validators
        .iter()
        .map(|v| v.address)
        .find(|a| *a != byz)
        .unwrap();

    let mut state = State::new(
        TestContext::new(),
        h,
        vs.clone(),
        Params {
            address: me,
            threshold_params: Default::default(),
            value_payload: ValuePayload::ProposalOnly,
            enabled: true,
        },
        1000,
        1000,
    );
    let metrics = Metrics::new();
    let mut walled_proposals = 0usize;

    let handle = |e: Effect<TestContext>, walled: &mut usize| -> Result<Resume<TestContext>, ()> {
        use Effect::*;
        Ok(match e {
            VerifySignature(_, _, r) => r.resume_with(true),
            WalAppend(_, Input::Proposal(_), r) => {
                *walled += 1;
                r.resume_with(())
            }
            WalAppend(_, _, r) => r.resume_with(()),
            SignVote(v, r) => r.resume_with(malachitebft_core_types::SignedVote::new(v, Signature::test())),
            _ => Resume::Continue,
        })
    };

    let _: Result<(), Error<TestContext>> = process!(
        input: Input::StartHeight(h, vs.clone(), false, None, Default::default()),
        state: &mut state,
        metrics: &metrics,
        with: e => handle(e, &mut walled_proposals)
    );

    // Rounds far beyond current round 0 for which `byz` is the proposer.
    let rounds: Vec<u32> = (1_000u32..1_000_000)
        .filter(|r| ctx.select_proposer(&vs, h, Round::new(*r)).address == byz)
        .take(2_000)
        .collect();

    for r in &rounds {
        let p = Proposal::new(h, Round::new(*r), Value::new(u64::from(*r)), Round::Nil, byz);
        let _: Result<(), Error<TestContext>> = process!(
            input: Input::Proposal(SignedProposal::new(p, Signature::test())),
            state: &mut state,
            metrics: &metrics,
            with: e => handle(e, &mut walled_proposals)
        );
    }

    eprintln!(
        "far-future proposals sent: {}, WAL-appended: {walled_proposals}, consensus round: {}",
        rounds.len(),
        state.round()
    );
    assert_eq!(state.round(), Round::new(0));
    assert_eq!(walled_proposals, rounds.len());
}
