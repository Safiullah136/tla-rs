//! Executable expiry-policy trace adapter and arithmetic/admission-boundary smoke.
use crate::libp2p_kad::records::expiry;

pub fn trace(line: &str) -> String {
    let mut parts = line.split_whitespace();
    let ttl = parts.next().unwrap().parse::<u64>().unwrap();
    let exp = parts.next().unwrap().parse::<u32>().unwrap();
    assert!(parts.next().is_none());
    expiry::exp_decrease(ttl, exp).to_string()
}

pub fn run() {
    let ttls = [0, 1, 999_999_999, 1_000_000_000, 1_999_999_999,
        2_000_000_000, 3_000_000_001, u64::MAX];
    let exponents = [0, 1, 31, 32, 63, 64, 65, u32::MAX];
    for ttl in ttls {
        let mut previous = ttl;
        for exp in exponents {
            let ticks = expiry::exp_decrease(ttl, exp);
            assert!(ticks <= previous);
            assert_eq!(ticks % expiry::SECOND, 0);
            if ttl < expiry::SECOND || exp >= 64 { assert_eq!(ticks, 0); }
            previous = ticks;
        }
    }
    assert_eq!(expiry::exp_decrease(1_999_999_999, 0), expiry::SECOND);
    assert_eq!(expiry::exp_decrease(1_999_999_999, 1), 0);
    assert_eq!(expiry::exp_decrease(3_000_000_001, 1), expiry::SECOND);
    assert_eq!(expiry::exp_decrease(u64::MAX, 0), 18_446_744_073_000_000_000);
    assert_eq!(expiry::exp_decrease(u64::MAX, 1), 9_223_372_036_000_000_000);
    assert_eq!(expiry::exp_decrease(u64::MAX, 31), 8_000_000_000);
    assert_eq!(expiry::exp_decrease(u64::MAX, 32), 4_000_000_000);
    assert_eq!(expiry::source_exponent(0, 20), 0);
    assert_eq!(expiry::source_exponent(20, 20), 0);
    assert_eq!(expiry::source_exponent(21, 20), 1);
    assert_eq!(expiry::deadline(None, usize::MAX, 20, u64::MAX), None);
    assert_eq!(expiry::deadline(Some(3_500_000_000), 21, 20, 7), Some(1_000_000_007));
    assert_eq!(expiry::deadline(Some(u64::MAX), 84, 20, u64::MAX), Some(u64::MAX));
    #[cfg(target_pointer_width = "64")]
    {
        // Source cast wraps: population monotonicity stops at u32::MAX.
        let boundary = 20 + u32::MAX as usize;
        assert_eq!(expiry::source_exponent(boundary, 20), u32::MAX);
        assert_eq!(expiry::source_exponent(boundary + 1, 20), 0);
        assert_eq!(expiry::deadline(Some(2_000_000_000), boundary, 20, 7), Some(7));
        assert_eq!(expiry::deadline(Some(2_000_000_000), boundary + 1, 20, 7), Some(2_000_000_007));
    }
    println!("expiry port: 64-case decay matrix, flooring, narrowing wrap and representable deadlines passed");
}
