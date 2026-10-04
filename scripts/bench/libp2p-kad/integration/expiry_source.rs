// Access-only adapter appended to behaviour.rs in the generated full crate.
// Calls the real private helper; no production-fork changes or algorithm copy.
// Trace input: normalized u64 nanosecond TTL, then u32 exponent.
pub(crate) fn refinement_expiry_trace(line: &str) -> String {
    let mut parts = line.split_whitespace();
    let ttl = parts.next().unwrap().parse::<u64>().unwrap();
    let exp = parts.next().unwrap().parse::<u32>().unwrap();
    assert!(parts.next().is_none());
    exp_decrease(std::time::Duration::from_nanos(ttl), exp).as_nanos().to_string()
}
