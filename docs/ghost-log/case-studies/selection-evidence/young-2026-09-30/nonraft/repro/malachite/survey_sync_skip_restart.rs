//! Survey lead (not upstream): a round skip caused by a *sync* commit certificate is
//! not recorded in the WAL, so WAL replay does not reconstruct the round the node
//! voted in, and nothing in the core stops the node from later signing a different
//! vote in that round.
//!
//! Pre-crash: the node (v_me) is at h=1, r=0. Sync delivers a verified commit
//! certificate for (h=1, r=2, X) without the value (the host has not answered
//! `CertVerifiedSyncValue` yet, or the peer sent unusable value bytes). The driver
//! turns the certificate into `SkipRound(2)` (mux.rs `store_and_multiplex_commit_certificate`).
//! Its propose timer at r=2 fires and it prevotes nil at r=2. WAL: [Timeout(propose,2),
//! Vote(own nil prevote, r=2)] — `SyncValueResponse` is not a WAL entry (engine/src/wal/entry.rs).
//!
//! Crash, then replay exactly those WAL entries into a fresh state (what
//! engine/src/consensus.rs `wal_replay` does when sync has not decided within
//! `wal_replay_delay`). The node ends at r=0, not r=2.
//!
//! Post-replay live inputs: two peers' round-2 prevotes for X (f+1, skip to r=2), then
//! the round-2 proposal for X. The node prevotes X at r=2: a second, conflicting
//! prevote at (h=1, r=2).
//!
//! This demonstrates the core-level mechanism only. End-to-end it additionally needs
//! a crash in the window between the certificate-induced skip and the decision, and
//! sync failing to re-deliver the certificate within `wal_replay_delay` (default 5 s).

use arc_malachitebft_core_consensus::{
    process, Effect, Error, Input, Params, Resumable, Resume, SignedConsensusMsg, State,
    ValuePayload,
};
use malachitebft_core_types::{
    ExtendedCommitCertificate, ExtendedCommitSignature, NilOrVal, Round, SignedProposal,
    SignedVote, Timeout, ValueResponse, VoteType,
};
use malachitebft_metrics::Metrics;
use malachitebft_peer::PeerId;
use malachitebft_test::utils::validators::make_validators;
use malachitebft_test::{
    Address, Height, Proposal, Signature, TestContext, Validator, ValidatorSet, Value, ValueId,
    Vote,
};

use bytes::Bytes;

#[derive(Default)]
struct Captured {
    wal: Vec<Input<TestContext>>,
    published_votes: Vec<SignedVote<TestContext>>,
}

fn handle_effect(
    effect: Effect<TestContext>,
    cap: &mut Captured,
) -> Result<Resume<TestContext>, ()> {
    use Effect::*;
    Ok(match effect {
        VerifySignature(_, _, r) => r.resume_with(true),
        VerifyPolkaCertificate(_, _, _, r) => r.resume_with(Ok(())),
        VerifyRoundCertificate(_, _, _, r) => r.resume_with(Ok(())),
        VerifyCommitCertificate(_, _, _, r) => r.resume_with(Ok(())),
        VerifyExtendedCommitCertificate(_, _, _, _, r) => r.resume_with(Ok(())),
        SignVote(vote, r) => r.resume_with(SignedVote::new(vote, Signature::test())),
        SignProposal(proposal, r) => r.resume_with(SignedProposal::new(proposal, Signature::test())),
        WalAppend(_, entry, r) => {
            cap.wal.push(entry);
            r.resume_with(())
        }
        PublishConsensusMsg(msg, r) => {
            if let SignedConsensusMsg::Vote(v) = &msg {
                cap.published_votes.push(v.clone());
            }
            r.resume_with(())
        }
        ExtendVote(_, _, _, r) => r.resume_with(None),
        VerifyVoteExtension(_, _, _, _, _, _, r) => r.resume_with(Ok(())),
        _ => Resume::Continue,
    })
}

fn drive(
    state: &mut State<TestContext>,
    metrics: &Metrics,
    inputs: Vec<Input<TestContext>>,
    cap: &mut Captured,
) {
    for input in inputs {
        let _: Result<(), Error<TestContext>> = process!(
            input: input,
            state: state,
            metrics: metrics,
            with: e => handle_effect(e, cap)
        );
    }
}

fn make_state(validators: &[Validator], my_addr: Address) -> State<TestContext> {
    State::new(
        TestContext::new(),
        Height::new(1),
        ValidatorSet::new(validators.to_vec()),
        Params {
            address: my_addr,
            threshold_params: Default::default(),
            value_payload: ValuePayload::ProposalOnly,
            enabled: true,
        },
        1000,
        1000,
    )
}

fn prevote(addr: Address, round: u32, v: NilOrVal<ValueId>) -> SignedVote<TestContext> {
    SignedVote::new(
        Vote::new_prevote(Height::new(1), Round::new(round), v, addr),
        Signature::test(),
    )
}

fn my_prevotes_at(cap: &Captured, me: Address, round: Round) -> Vec<NilOrVal<ValueId>> {
    cap.published_votes
        .iter()
        .filter(|v| {
            v.message.validator_address == me
                && v.message.round == round
                && v.message.typ == VoteType::Prevote
        })
        .map(|v| v.message.value)
        .collect()
}

#[test]
fn sync_certificate_round_skip_is_not_replayed_and_allows_conflicting_prevote() {
    let validators: Vec<Validator> = make_validators([1, 1, 1, 1])
        .into_iter()
        .map(|(v, _)| v)
        .collect();
    let vs = ValidatorSet::new(validators.clone());
    let ctx = TestContext::new();
    let h = Height::new(1);
    let r2 = Round::new(2);

    // Pick "me" as a validator that is neither proposer of r=0 nor of r=2.
    let p0 = ctx.select_proposer(&vs, h, Round::new(0)).address;
    let p2 = ctx.select_proposer(&vs, h, r2).address;
    let me = validators
        .iter()
        .map(|v| v.address)
        .find(|a| *a != p0 && *a != p2)
        .unwrap();
    let others: Vec<Address> = validators
        .iter()
        .map(|v| v.address)
        .filter(|a| *a != me)
        .collect();

    let x = Value::new(0x5151);
    let x_id = x.id();

    // Commit certificate for (h=1, r=2, X) signed by the three other validators.
    let cert = ExtendedCommitCertificate {
        height: h,
        round: r2,
        value_id: x_id,
        commit_signatures: others
            .iter()
            .map(|a| ExtendedCommitSignature::new(*a, Signature::test(), None))
            .collect(),
    };

    // ---- Pre-crash run ----
    let pre = vec![
        Input::StartHeight(h, vs.clone(), false, None, Default::default()),
        Input::SyncValueResponse(ValueResponse::new(
            PeerId::random(),
            Bytes::from("unusable-bytes"),
            cert,
        )),
    ];
    let mut s_pre = make_state(&validators, me);
    let mut cap_pre = Captured::default();
    let m_pre = Metrics::new();
    drive(&mut s_pre, &m_pre, pre, &mut cap_pre);
    assert_eq!(s_pre.round(), r2, "sync certificate should skip the node to r=2");

    drive(
        &mut s_pre,
        &m_pre,
        vec![Input::TimeoutElapsed(Timeout::propose(r2))],
        &mut cap_pre,
    );
    assert_eq!(my_prevotes_at(&cap_pre, me, r2), vec![NilOrVal::Nil]);
    assert!(
        !cap_pre
            .wal
            .iter()
            .any(|e| matches!(e, Input::SyncValueResponse(_))),
        "sync response is not a WAL entry"
    );

    // ---- Crash; replay the WAL into a fresh state ----
    let mut replay = vec![Input::StartHeight(h, vs.clone(), false, None, Default::default())];
    replay.extend(cap_pre.wal.clone());
    let mut s_post = make_state(&validators, me);
    let mut cap_post = Captured::default();
    let m_post = Metrics::new();
    drive(&mut s_post, &m_post, replay, &mut cap_post);
    assert_eq!(
        s_post.round(),
        Round::new(0),
        "replay does not reconstruct the certificate-induced skip to r=2"
    );

    // ---- Post-replay live inputs ----
    let live = vec![
        // f+1 peers' round-2 prevotes for X (e.g. rebroadcasts) -> SkipRound(2).
        Input::Vote(prevote(others[0], 2, NilOrVal::Val(x_id))),
        Input::Vote(prevote(others[1], 2, NilOrVal::Val(x_id))),
        // The round-2 proposal for X (e.g. restreamed by its proposer).
        Input::Proposal(SignedProposal::new(
            Proposal::new(h, r2, x.clone(), Round::Nil, p2),
            Signature::test(),
        )),
    ];
    drive(&mut s_post, &m_post, live, &mut cap_post);
    assert_eq!(s_post.round(), r2);

    let pre_votes = my_prevotes_at(&cap_pre, me, r2);
    let post_votes = my_prevotes_at(&cap_post, me, r2);
    eprintln!("pre-crash prevotes at r=2: {pre_votes:?}; post-crash: {post_votes:?}");
    assert_eq!(pre_votes, vec![NilOrVal::Nil]);
    assert!(
        post_votes.contains(&NilOrVal::Val(x_id)),
        "node signed and published a conflicting prevote at (h=1, r=2)"
    );
}
