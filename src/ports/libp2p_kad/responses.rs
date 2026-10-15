//! Behaviour's corrected PUT response path composed from verified components.
//! The host supplies the authenticated source and retained QueryInfo context;
//! neither an ACK nor quorum implies application acceptance or storage.
use vstd::prelude::*;
use super::{correlation::{self, Context, Token, Kind, Disposition}, fixed::{self, Fixed, Entry, Status}, records::Publication, model::Distance};

verus! {
pub open spec fn succeeded(peers: Seq<Entry>, key: Distance) -> bool {
    exists|i: int| #![auto] 0 <= i < peers.len() && peers[i].key == key && peers[i].status == Status::Succeeded
}
pub open spec fn linked(peers: Seq<Entry>, votes: Seq<Distance>) -> bool {
    forall|i: int| 0 <= i < votes.len() ==> succeeded(peers, #[trigger] votes[i])
}
pub open spec fn ready(s: fixed::State, peer: Distance) -> bool {
    !s.finished && exists|i: int| #![auto] 0 <= i < s.peers.len() && s.peers[i].key == peer && s.peers[i].status == Status::Waiting
}

proof fn lemma_callback_link(s: fixed::State, votes: Seq<Distance>, index: int, status: Status)
    requires fixed::wf(s), linked(s.peers, votes), 0 <= index < s.peers.len(), s.peers[index].status == Status::Waiting,
    ensures !votes.contains(s.peers[index].key),
        linked(s.peers.update(index, Entry { status, ..s.peers[index] }), votes),
        status == Status::Succeeded ==> linked(s.peers.update(index, Entry { status, ..s.peers[index] }), votes.push(s.peers[index].key)),
{
    let changed = s.peers.update(index, Entry { status, ..s.peers[index] });
    assert forall|i: int| 0 <= i < votes.len() implies succeeded(changed, #[trigger] votes[i]) && votes[i] != s.peers[index].key by {
        assert(succeeded(s.peers, votes[i]));
        let j = choose|j: int| #![auto] 0 <= j < s.peers.len() && s.peers[j].key == votes[i] && s.peers[j].status == Status::Succeeded;
        assert(j != index);
        assert(s.peers[j].key != s.peers[index].key);
        assert(changed[j] == s.peers[j]);
        assert(succeeded(changed, votes[i]));
    };
    if status == Status::Succeeded {
        assert(changed[index].key == s.peers[index].key && changed[index].status == Status::Succeeded);
        assert(succeeded(changed, s.peers[index].key));
        assert forall|i: int| 0 <= i < votes.push(s.peers[index].key).len() implies
            succeeded(changed, #[trigger] votes.push(s.peers[index].key)[i]) by {};
    }
}

/// No caller-provided "new vote" assumption: it follows from a matching,
/// outstanding fixed request and the linkage to already accepted callbacks.
pub fn put_response(peers: &mut Fixed, publication: &mut Publication, context: &Context,
    source: Distance, token: Token, kind: Kind, key: &Vec<u8>, value: &Vec<u8>) -> (voted: bool)
    requires old(peers).inv(), old(publication).inv(), context.kind == Kind::PutRecord,
        linked(old(peers).peers@, old(publication).votes@),
    ensures peers.inv(), publication.inv(), linked(peers.peers@, publication.votes@),
        voted == (correlation::classify_spec(context, token, kind, key@, value@, false) == Disposition::Accept
            && ready(old(peers).state(), source)),
        voted ==> token == context.token && kind == Kind::PutRecord && key@ == context.key@ && value@ == context.value@
            && !old(publication).votes@.contains(source) && publication.votes@ == old(publication).votes@.push(source),
        !voted ==> publication.state() == old(publication).state(),
        token != context.token ==> peers.state() == old(peers).state(),
{
    let ghost before = peers.state();
    let ghost votes = publication.votes@;
    match correlation::classify(context, token, kind, key, value, false) {
        Disposition::Ignore => false,
        Disposition::FailContact => {
            let changed = peers.on_failure(source);
            proof {
                if changed {
                    let i = choose|i: int| #![auto] 0 <= i < before.peers.len() && before.peers[i].key == source
                        && peers.peers@ == before.peers.update(i, Entry { status: Status::Failed, ..before.peers[i] });
                    let waiting = choose|j: int| #![auto] 0 <= j < before.peers.len() && before.peers[j].key == source && before.peers[j].status == Status::Waiting;
                    assert(i == waiting);
                    lemma_callback_link(before, votes, i, Status::Failed);
                }
            }
            false
        },
        Disposition::Accept => {
            let changed = peers.on_success(source);
            if !changed { return false; }
            proof {
                let i = choose|i: int| #![auto] 0 <= i < before.peers.len() && before.peers[i].key == source
                    && peers.peers@ == before.peers.update(i, Entry { status: Status::Succeeded, ..before.peers[i] });
                let waiting = choose|j: int| #![auto] 0 <= j < before.peers.len() && before.peers[j].key == source && before.peers[j].status == Status::Waiting;
                assert(i == waiting);
                lemma_callback_link(before, votes, i, Status::Succeeded);
            }
            publication.accepted_ack(source);
            if publication.quorum_reached() { peers.finish(); }
            true
        },
    }
}
} // verus!
