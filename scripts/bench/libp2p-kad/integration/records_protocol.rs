// Access-only witness appended to protocol.rs; calls the actual pinned codec.
pub(crate) fn refinement_record_wire() {
    let key = record::Key::new(&b"wire-expiry");
    for (label, expires) in [
        ("none", None),
        ("subsecond", Some(Instant::now() + Duration::from_millis(800))),
        ("expired", Some(Instant::now() - Duration::from_secs(1))),
        ("large", Some(Instant::now() + Duration::from_secs(u32::MAX as u64 + 10))),
    ] {
        let mut record = Record::new(key.clone(), vec![7]);
        record.expires = expires;
        let proto = record_to_proto(record);
        let ttl = proto.ttl;
        let decoded = record_from_proto(proto).unwrap();
        println!("RECORD_WIRE {label}: ttl={ttl} finite={}", decoded.expires.is_some());
        if label == "none" { assert!(decoded.expires.is_none()); }
        if label == "subsecond" {
            assert_eq!(decoded.expires.is_some(), crate::REFINEMENT_CORRECTED);
        }
        if label == "large" && crate::REFINEMENT_CORRECTED { assert_eq!(ttl, u32::MAX); }
        if label == "expired" { assert_eq!(ttl, 1); assert!(decoded.expires.is_some()); }
    }
}
