//! behaviour.rs::exp_decrease and record_received's local expiration policy.
//! TTLs are normalized u64 nanoseconds: floor to seconds BEFORE shifting, then
//! convert back. `num_between` is count_nodes_between's estimator, not an exact
//! geometric closer-peer count. The source narrows max(k, num_between) - k to
//! u32, including wrap for differences above u32::MAX; population monotonicity
//! is therefore asserted only before that narrowing boundary. Instant addition
//! is represented only when the resulting nanosecond deadline fits u64.
use vstd::prelude::*;

verus! {

pub const SECOND: u64 = 1_000_000_000;

pub open spec fn beyond(num_between: usize, k: usize) -> nat {
    if num_between > k { (num_between - k) as nat } else { 0 }
}
pub open spec fn exponent(num_between: usize, k: usize) -> u32 {
    beyond(num_between, k) as u32
}
pub fn source_exponent(num_between: usize, k: usize) -> (exp: u32)
    ensures exp == exponent(num_between, k),
        beyond(num_between, k) <= u32::MAX ==> exp as nat == beyond(num_between, k),
{
    let maximum = if num_between > k { num_between } else { k };
    (maximum - k) as u32
}

pub open spec fn decay(ttl: u64, exp: u32) -> nat {
    if exp >= 64 { 0 } else { ((ttl / SECOND) >> exp) as nat * SECOND as nat }
}

pub proof fn lemma_decay(ttl: u64, exp: u32)
    ensures decay(ttl, exp) <= ttl,
        exp >= 64 ==> decay(ttl, exp) == 0,
        ttl < SECOND ==> decay(ttl, exp) == 0,
        exp == 0 ==> decay(ttl, exp) == (ttl / SECOND) as nat * SECOND as nat,
{
    let seconds = ttl / SECOND;
    assert(seconds as nat * SECOND as nat <= ttl as nat) by(nonlinear_arith)
        requires seconds == ttl / SECOND, SECOND == 1_000_000_000;
    if exp < 64 {
        assert(seconds >> exp <= seconds) by(bit_vector);
        if ttl < SECOND {
            assert(seconds == 0) by(nonlinear_arith)
                requires seconds == ttl / SECOND, ttl < SECOND, SECOND == 1_000_000_000;
            assert(0u64 >> exp == 0u64) by(bit_vector);
        }
        if exp == 0 {
            assert(seconds >> exp == seconds) by(bit_vector) requires exp == 0;
        }
    }
}

/// Actual checked_shr semantics, without shifting by an out-of-range amount.
pub fn exp_decrease(ttl: u64, exp: u32) -> (ticks: u64)
    ensures ticks as nat == decay(ttl, exp), ticks <= ttl,
        exp >= 64 || ttl < SECOND ==> ticks == 0,
        exp == 0 ==> ticks == ttl / SECOND * SECOND,
{
    proof { lemma_decay(ttl, exp); }
    if exp >= 64 { 0 } else { ((ttl / SECOND) >> exp) * SECOND }
}

pub proof fn theorem_decay_monotonic(ttl: u64, low: u32, high: u32)
    requires low <= high,
    ensures decay(ttl, high) <= decay(ttl, low),
{
    if high < 64 {
        let seconds = ttl / SECOND;
        assert(seconds >> high <= seconds >> low) by(bit_vector)
            requires low <= high, high < 64;
    }
}

/// No global population-monotonicity claim: the source's `as u32` wraps.
pub proof fn theorem_population_monotonic(ttl: u64, low: usize, high: usize, k: usize)
    requires low <= high, beyond(high, k) <= u32::MAX,
    ensures decay(ttl, exponent(high, k)) <= decay(ttl, exponent(low, k)),
{
    assert(beyond(low, k) <= beyond(high, k));
    assert(exponent(low, k) as nat == beyond(low, k));
    assert(exponent(high, k) as nat == beyond(high, k));
    theorem_decay_monotonic(ttl, exponent(low, k), exponent(high, k));
}

/// At the first wrap boundary, the exponent resets to zero, not u32::MAX.
pub proof fn theorem_cast_wrap(num_between: usize, k: usize)
    requires beyond(num_between, k) == 4_294_967_296,
    ensures exponent(num_between, k) == 0,
{
    assert(exponent(num_between, k) == (4_294_967_296u64 as u32));
    assert((4_294_967_296u64 as u32) == 0u32) by(bit_vector);
}

pub open spec fn representable(ttl: Option<u64>, num_between: usize, k: usize, now: u64) -> bool {
    match ttl {
        None => true,
        Some(ttl) => now as nat + decay(ttl, exponent(num_between, k)) <= u64::MAX,
    }
}
pub open spec fn local_deadline(ttl: Option<u64>, num_between: usize, k: usize, now: u64) -> Option<u64> {
    match ttl {
        None => None,
        Some(ttl) => Some((now as nat + decay(ttl, exponent(num_between, k))) as u64),
    }
}
pub fn deadline(ttl: Option<u64>, num_between: usize, k: usize, now: u64) -> (expires: Option<u64>)
    requires representable(ttl, num_between, k, now),
    ensures expires == local_deadline(ttl, num_between, k, now),
        expires.is_none() == ttl.is_none(),
        expires.is_some() ==> now <= expires.unwrap()
            && expires.unwrap() as nat <= now as nat + ttl.unwrap() as nat,
{
    match ttl {
        None => None,
        Some(ttl) => {
            let exp = source_exponent(num_between, k);
            Some(now + exp_decrease(ttl, exp))
        },
    }
}

} // verus!
