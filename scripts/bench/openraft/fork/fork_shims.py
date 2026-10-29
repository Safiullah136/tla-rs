#!/usr/bin/env python3
"""[O6 fork] The port's runtime shims mapped to the real crates, in the fork's copy of the port.
The port stands in for the async runtime, randomness, streams and errors with its own reduced copies
(shims/, T1); in the fork the runtime is openraft's, so these become re-exports of what openraft's own
code uses (as the Timely fork does with fork_shims.py). Usage: fork_shims.py PORT_COPY FORK_SRC"""
import os, re, shutil, sys

P, F = sys.argv[1], sys.argv[2]
S = os.path.join(P, "shims")

# openraft-rt: the real crate (the port's copy is the same crate, seeded)
shutil.rmtree(os.path.join(S, "openraft_rt"))
os.makedirs(os.path.join(S, "openraft_rt"))
open(os.path.join(S, "openraft_rt/mod.rs"), "w").write(
    "//! [O6 fork] the real openraft-rt crate (the port carries a seeded copy).\npub use openraft_rt::*;\n")

# the host runtime: tokio
open(os.path.join(S, "host_runtime.rs"), "w").write("""//! [O6 fork] The runtime of the type configuration: openraft's Tokio runtime (the port's
//! `HostRuntime` was a std stand-in for verification-only builds).
pub type HostRuntime = openraft_rt_tokio::TokioRuntime;
pub type HostInstant = openraft_rt_tokio::TokioInstant;
pub type HostOneshotSender<T> = openraft_rt_tokio::TokioOneshotSender<T>;
pub type HostWatchReceiver<T> = openraft_rt_tokio::TokioWatchReceiver<T>;
pub type HostMpscSender<T> = openraft_rt_tokio::TokioMpscSender<T>;
""")

def replace_mod(text, name, body):
    m = re.search(r"^pub mod %s \{\n" % name, text, re.M)
    assert m, name
    i = m.start(); j = m.end(); d = 1
    while d:
        c = text[j]
        d += (c == "{") - (c == "}")
        j += 1
    return text[:i] + body + text[j:]

p = os.path.join(S, "mod.rs")
t = open(p).read()
t = replace_mod(t, "rand", "/// [O6 fork] the real rand crate\npub mod rand {\n    pub use ::rand::*;\n}")
t = replace_mod(t, "anyerror", "/// [O6 fork] the real anyerror crate\npub mod anyerror {\n    pub use ::anyerror::*;\n}")
t = replace_mod(t, "futures_util", "/// [O6 fork] the real futures-util crate\npub mod futures_util {\n    pub use ::futures_util::*;\n}")
# the replicate-batch histogram is shared with the core's runtime statistics: openraft's own type
m = re.search(r"\n    #\[derive\(Debug, Clone, Default\)\]\n    pub struct SharedReplicateBatch\(PhantomData<\(\)>\);\n\n    impl SharedReplicateBatch \{\n        pub fn record\(&self, _value: u64\) \{\}\n    \}\n", t)
assert m, "SharedReplicateBatch"
t = t[:m.start()] + "\n    /// [O6 fork] openraft's own (the port's is compiled out)\n    pub(crate) use crate::core::SharedReplicateBatch;\n" + t[m.end():]
open(p, "w").write(t)
print("fork shims: openraft_rt, host_runtime, rand, anyerror, futures_util mapped to the real crates")
