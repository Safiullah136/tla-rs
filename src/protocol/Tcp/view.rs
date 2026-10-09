//! [N3-3] What an implementation's coupling to the endpoint spec needs and is not specific to one
//! implementation (docs/ghost-log/smoltcp/coupling.md §2): offsets modulo 2^32, the stream index at
//! SND.UNA, and the configuration the proofs fix.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;

verus! {

/// `x` modulo 2^32, as a signed 32-bit value (the wire's sequence numbers).
pub open spec fn wrapm(x: int) -> int {
    let m = x % 0x1_0000_0000;
    if m >= 0x8000_0000 { m - 0x1_0000_0000 } else { m }
}

/// The maximum segment lifetime the proofs assume (RFC 9293 §3.4.2). Left open here: TIME-WAIT's
/// obligation is stated against it (coupling.md §5, P4).
pub uninterp spec fn msl() -> nat;

pub open spec fn tcp_cfg() -> Config {
    Config { msl: msl() }
}

/// The stream index of the first byte not yet acknowledged: offset `una` is stream index `una - 1`
/// (offset 0 is the SYN), capped at the end of `out` (past it is the FIN).
pub open spec fn una_data(e: Endpoint) -> nat {
    if e.una == 0 { 0 } else if e.una - 1 > e.out.len() { e.out.len() } else { (e.una - 1) as nat }
}

/// The bytes written and not yet acknowledged.
pub open spec fn unacked(e: Endpoint) -> Seq<u8> {
    e.out.subrange(una_data(e) as int, e.out.len() as int)
}

/// What every reachable endpoint satisfies, as the coupling uses it: `robust::inv`, and nothing was
/// sent past the bytes written, the SYN and (once queued) the FIN.
pub open spec fn ep_ok(e: Endpoint) -> bool {
    &&& super::robust::inv(e)
    &&& e.max_sent <= e.out.len() + 1 + (if e.fin_queued { 1nat } else { 0nat })
}

pub proof fn lemma_ep_ok_init()
    ensures ep_ok(init_endpoint()),
{
    super::robust::lemma_init();
}

/// Every step keeps `ep_ok`.
pub proof fn lemma_ep_ok_step(c: Config, now: nat, s: Endpoint, s2: Endpoint, recv: Option<Segment>,
    sent: Option<Segment>, step: Step)
    requires ep_ok(s), endpoint_step(c, now, s, s2, recv, sent, step),
    ensures ep_ok(s2),
{
    super::robust::lemma_step_inv(c, now, s, s2, recv, sent, step);
}

/// A run of steps keeps `ep_ok`.
pub proof fn lemma_ep_ok_chain(c: Config, s: Endpoint, t0: nat, rs: Seq<super::ghost_log::Rec>)
    requires ep_ok(s), super::ghost_log::chain_ok(c, s, t0, rs),
    ensures ep_ok(if rs.len() == 0 { s } else { rs.last().post }),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_ep_ok_step(c, rs[0].now, s, rs[0].post, rs[0].recv, rs[0].sent, rs[0].step);
        lemma_ep_ok_chain(c, rs[0].post, rs[0].now, rs.drop_first());
        if rs.len() > 1 { assert(rs.drop_first().last() == rs.last()); }
    }
}

/// Reading `n` bytes leaves the rest of the range.
pub proof fn lemma_range_skip(m: Map<nat, u8>, lo: nat, len: nat, n: nat)
    requires n <= len,
    ensures range(m, lo, len).skip(n as int) =~= range(m, lo + n, (len - n) as nat),
        range(m, lo, len).subrange(0, n as int) =~= range(m, lo, n),
{
}

/// Writing `bytes` adds them behind what is not yet acknowledged (while nothing past the written
/// bytes is acknowledged, i.e. before the FIN is).
pub proof fn lemma_unacked_write(e: Endpoint, bytes: Seq<u8>)
    requires e.una <= e.out.len() + 1,
    ensures unacked(Endpoint { out: e.out + bytes, ..e }) =~= unacked(e) + bytes,
{
}

/// `wrapm` is the identity on 32-bit values.
pub proof fn lemma_wrapm_id(x: int)
    requires -0x8000_0000 <= x < 0x8000_0000,
    ensures wrapm(x) == x,
{
    if x >= 0 { vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000nat); }
    else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x, 0x1_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod((x + 0x1_0000_0000) as nat, 0x1_0000_0000nat);
    }
}

} // verus!
