//! Synchronous tcp.rs timer and no-congestion-controller RTT estimator.
#![verifier::deprecated_postcondition_mut_ref_style(false)]
use vstd::prelude::*;
use super::types::*;
verus! {
#[derive(Copy, Clone, Debug, PartialEq, Eq, Structural)]
pub enum Timer { Idle, Retransmit(u64), FastRetransmit, ZeroWindowProbe(u64,u64), Close(u64) }
#[derive(Copy, Clone, Debug, PartialEq, Eq, Structural)]
pub enum AckDelay { Idle, Waiting(u64), Immediate }
pub struct Rtt {
    pub measured: bool, pub srtt: u64, pub variance: u64, pub rto: u64,
    pub count: u8, pub timestamp: Option<(u64,u64)>, pub max_seq: Option<u64>,
}
impl Rtt {
    pub open spec fn valid(&self) -> bool {
        self.srtt <= 536870911 && self.variance <= 536870911 && 1000 <= self.rto <= 60000
        && (self.timestamp.is_some() ==> self.timestamp.unwrap().1 < SEQ_SPACE)
        && (self.max_seq.is_some() ==> self.max_seq.unwrap() < SEQ_SPACE)
    }
    pub fn new() -> (r: Rtt)
        ensures r.valid(), r.rto == 1000, r.timestamp.is_none(),
    { Rtt { measured: false, srtt: 0, variance: 0, rto: 1000, count: 0, timestamp: None, max_seq: None } }
    pub fn on_send(&mut self, now: u64, seq: u64)
        requires old(self).valid(), seq < SEQ_SPACE,
        ensures final(self).valid(),
    {
        let fresh = match self.max_seq { None => true, Some(s) => seq_gt(seq,s) };
        if fresh {
            self.max_seq = Some(seq);
            if self.timestamp.is_none() { self.timestamp = Some((now,seq)); }
        }
    }
    pub fn on_ack(&mut self, now: u64, seq: u64)
        requires old(self).valid(), now <= 1000000000,
            old(self).timestamp.is_some() ==> old(self).timestamp.unwrap().0 <= now,
            old(self).timestamp.is_some() ==> now-old(self).timestamp.unwrap().0 <= 536870911,
        ensures final(self).valid(),
    {
        if let Some((sent, end)) = self.timestamp {
            if seq_ge(seq,end) {
                let sample = now - sent;
                if self.measured {
                    let delta = if self.srtt >= sample { self.srtt - sample } else { sample - self.srtt };
                    self.variance = (self.variance * 3 + delta + 3) / 4;
                    self.srtt = (self.srtt * 7 + sample + 7) / 8;
                } else { self.measured = true; self.srtt = sample; self.variance = sample / 2; }
                let margin = if self.variance * 4 > 5 { self.variance * 4 } else { 5 };
                let rto = self.srtt + margin;
                self.rto = if rto < 1000 { 1000 } else if rto > 60000 { 60000 } else { rto };
                self.count = 0;
                self.timestamp = None;
            }
        }
    }
    pub fn on_rto(&mut self)
        requires old(self).valid(), old(self).count < 255,
        ensures final(self).valid(), final(self).rto == if old(self).rto * 2 < 60000 { old(self).rto * 2 } else { 60000 },
    {
        self.rto = if self.rto * 2 < 60000 { self.rto * 2 } else { 60000 };
        self.count += 1;
        if self.count >= 3 { self.measured = false; }
    }
}
}
