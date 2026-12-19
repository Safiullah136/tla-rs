#!/usr/bin/env python3
"""Make an "original + NT2" smoltcp: the port's only change to congestion.rs (port-audit NT2),
applied to an unmodified checkout, so that its effect on the benchmark can be measured alone.
`AnyController::inner`/`inner_mut` return the enum itself instead of a trait object, and the enum
has one inherent method per `Controller` method, dispatching by `match` (as the port does). tcp.rs is untouched: its `inner_mut().method(..)` calls now
resolve statically. Usage: patch_nt2.py <checkout>"""
import re, sys
p = sys.argv[1] + "/src/socket/tcp/congestion.rs"
s = open(p).read()
s, n1 = re.subn(r"pub fn inner_mut\(&mut self\) -> &mut dyn Controller \{.*?\n    \}\n",
    "pub fn inner_mut(&mut self) -> &mut Self {\n        self\n    }\n", s, count=1, flags=re.S)
s, n2 = re.subn(r"pub fn inner\(&self\) -> &dyn Controller \{.*?\n    \}\n",
    "pub fn inner(&self) -> &Self {\n        self\n    }\n", s, count=1, flags=re.S)
assert n1 == 1 and n2 == 1
s = s.replace("#[allow(unused_variables)]\npub(super) trait Controller", "#[allow(unused_variables, unreachable_code)]\npub(super) trait Controller", 1)
methods = [
    ("window(&self) -> usize", "window()"),
    ("set_remote_window(&mut self, remote_window: usize)", "set_remote_window(remote_window)"),
    ("on_ack(&mut self, now: Instant, len: usize, in_flight: usize, rtt: &RttEstimator)", "on_ack(now, len, in_flight, rtt)"),
    ("on_dup_ack(&mut self, now: Instant, len: usize, in_flight: usize)", "on_dup_ack(now, len, in_flight)"),
    ("on_rto(&mut self, now: Instant, in_flight: usize)", "on_rto(now, in_flight)"),
    ("on_loss(&mut self, now: Instant, in_flight: usize)", "on_loss(now, in_flight)"),
    ("pre_transmit(&mut self, now: Instant)", "pre_transmit(now)"),
    ("post_transmit(&mut self, now: Instant, len: usize)", "post_transmit(now, len)"),
    ("set_mss(&mut self, mss: usize)", "set_mss(mss)"),
]
impl = ["\n// [N6 attribution] NT2: dispatch by match, as the port does.\n#[allow(unreachable_code, unreachable_patterns, dead_code)]\nimpl AnyController {"]
for sig, call in methods:
    impl.append(f"    #[inline]\n    pub(super) fn {sig} {{\n        match self {{\n            AnyController::None(c) => c.{call},\n"
                f"            #[cfg(feature = \"socket-tcp-reno\")]\n            AnyController::Reno(c) => c.{call},\n"
                f"            #[cfg(feature = \"socket-tcp-cubic\")]\n            AnyController::Cubic(c) => c.{call},\n        }}\n    }}")
impl.append("}\n")
s += "\n".join(impl)
open(p, "w").write(s)
