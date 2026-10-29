use crate::kbucket::{Key, KeyBytes};
use libp2p_identity::PeerId;
use std::sync::LazyLock;

pub(crate) fn fixture() -> &'static (KeyBytes, Vec<Key<PeerId>>) {
    static FIXTURE: LazyLock<(KeyBytes, Vec<Key<PeerId>>)> = LazyLock::new(|| {
        let target = KeyBytes::new(*b"ghost-log-refinement/complete-lookup");
        let mut peers = (0u64..48).map(|i| {
            let mut raw = vec![0x12, 0x20];
            let mut digest = [0x5a; 32];
            digest[..8].copy_from_slice(&i.to_be_bytes());
            raw.extend_from_slice(&digest);
            Key::from(PeerId::from_bytes(&raw).unwrap())
        }).collect::<Vec<_>>();
        peers.sort_unstable_by_key(|peer| peer.distance(&target));
        assert!(peers.windows(2).all(|pair| pair[0].distance(&target) < pair[1].distance(&target)));
        (target, peers)
    });
    &FIXTURE
}

pub(crate) fn distances() -> String {
    let (target, peers) = fixture();
    peers.iter().map(|key| {
        let bytes = key.distance(target).0.to_big_endian();
        bytes.chunks_exact(8).map(|chunk| u64::from_be_bytes(chunk.try_into().unwrap()).to_string())
            .collect::<Vec<_>>().join(",")
    }).collect::<Vec<_>>().join(";")
}
