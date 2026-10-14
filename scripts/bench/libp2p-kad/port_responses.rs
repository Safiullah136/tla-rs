use crate::libp2p_kad::{closest::Poll, correlation::{Context, Token, Kind}, fixed::Fixed,
    records::{Publication, Quorum}, model::Distance, responses::put_response};

pub fn run() {
    let one = Distance { words: [0, 0, 0, 1] };
    let two = Distance { words: [0, 0, 0, 2] };
    let unknown = Distance { words: [0, 0, 0, 9] };
    let token = Token { query: 0, generation: 2 };
    let context = Context { token, kind: Kind::PutRecord, key: b"key".to_vec(), value: b"value".to_vec() };
    for corrupted in [false, true] {
        let mut peers = Fixed::new(vec![one, two, two], 2);
        let mut publication = Publication::new(Quorum::All, 2, 0);
        assert_eq!(peers.next(), Poll::Contact(0));
        assert_eq!(peers.next(), Poll::Contact(1));
        assert!(!put_response(&mut peers, &mut publication, &context, unknown, token, Kind::PutRecord, &context.key, &context.value));
        assert!(!put_response(&mut peers, &mut publication, &context, one, Token { query: 0, generation: 1 }, Kind::PutRecord, &context.key, &context.value));
        assert_eq!(peers.num_waiting, 2);
        let supplied_key = if corrupted { b"wrong".to_vec() } else { context.key.clone() };
        assert_eq!(put_response(&mut peers, &mut publication, &context, one, token, Kind::PutRecord, &supplied_key, &context.value), !corrupted);
        assert!(!publication.quorum_reached());
        assert!(put_response(&mut peers, &mut publication, &context, two, token, Kind::PutRecord, &context.key, &context.value));
        assert!(!put_response(&mut peers, &mut publication, &context, two, token, Kind::PutRecord, &context.key, &context.value));
        assert_eq!(publication.votes, if corrupted { vec![two] } else { vec![one, two] });
        assert_eq!(publication.quorum_reached(), !corrupted);
        assert_eq!(peers.next(), Poll::Finished);
        assert!(!put_response(&mut peers, &mut publication, &context, one, token, Kind::PutRecord, &context.key, &context.value));
    }
    println!("response composition smoke: stale/unknown/mismatched/duplicate callbacks cannot vote; distinct matching acknowledgements reach quorum");
}
