#!/usr/bin/env python3
"""[N6 fork] Put the verified port into a copy of smoltcp at the pin (port-audit.md §6.2).

The port's TCP socket (socket/tcp.rs and the congestion controllers) and its storage (assembler,
ring buffer) replace smoltcp's files of the same name. The port's environment shims are mapped back
to smoltcp's own modules: the port's `wire`, `time`, `rand`, `socket` (`Context`, `PollAt`) and
`shims::{config, phy, managed}` become `crate::wire`, `crate::time`, ..., `managed`. So the interface,
the examples and the TCP socket use one set of types. The spec the ghost code refers to
(src/protocol/Tcp) becomes `crate::protocol::Tcp`; vstd is a dependency. The original's unit-test
modules are appended verbatim to the port files they test.
Usage: fork_layout.py ROOT FORK_CRATE_DIR"""
import os, re, shutil, sys
ROOT, F = sys.argv[1], sys.argv[2]
P = ROOT + "/src/ports/smoltcp"
ORIG = ROOT + "/third_party/smoltcp"

# `#[cfg(test)]` or `#[cfg(all(test, ...))]`, then `mod test {` / `mod tests {`
TEST_HDR = r"\n#\[cfg\((?:all\()?test[^\]\n]*\]\nmod tests? \{\n"

def test_module(path):
    """The original file's trailing `#[cfg(test)] mod test {...}` block."""
    s = open(path).read()
    m = re.search(TEST_HDR, s)
    assert m, path
    return s[m.start():]

PATHS = [
    (r"crate::ports::smoltcp::shims::managed::", "::managed::"),
    (r"crate::ports::smoltcp::shims::config::", "crate::config::"),
    (r"crate::ports::smoltcp::shims::phy::", "crate::phy::"),
    (r"crate::ports::smoltcp::\{", "crate::{"),
    (r"crate::ports::smoltcp::", "crate::"),
]
def remap(s):
    for a, b in PATHS:
        s = re.sub(a, b, s)
    # the one spec-only item the socket takes from the port's `wire` (smoltcp's has none)
    s = s.replace("use crate::wire::tcp::wrap32; // [N2]",
                  "#[cfg(verus_keep_ghost)]\nuse crate::wire::tcp::wrap32; // [N2] (spec only; the fork's wire is smoltcp's)")
    # [perf] N10's wire record, named only in specifications, lives in the port's own `Context` stub (smoltcp's
    # `socket` module has none)
    s = s.replace("use crate::socket::{WireSeg, wire_of}; // [N10-3]",
                  "#[cfg(verus_keep_ghost)]\nuse crate::socket::{WireSeg, wire_of}; // [N10-3] (spec only)")
    # statement-level verifier attributes (loops) only steer the proof; rustc rejects them there
    s = re.sub(r"^\s*#\[verifier::(loop_isolation\([a-z]+\)|allow_complex_invariants)\]\s*(//[^\n]*)?\n", "", s, flags=re.M)
    # `#[verifier::...]` written outside `verus!` is Verus's only: under rustc it is a cfg_attr
    s = re.sub(r"^(\s*)#\[verifier::(external|external_body)\]", r"\1#[cfg_attr(verus_keep_ghost, verifier::\2)]", s, flags=re.M)
    return s

FILES = {
    "socket/tcp.rs": "src/socket/tcp.rs",
    "socket/tcp/congestion.rs": "src/socket/tcp/congestion.rs",
    "socket/tcp/congestion/no_control.rs": "src/socket/tcp/congestion/no_control.rs",
    "socket/tcp/congestion/reno.rs": "src/socket/tcp/congestion/reno.rs",
    "socket/tcp/congestion/cubic.rs": "src/socket/tcp/congestion/cubic.rs",
    "storage/assembler.rs": "src/storage/assembler.rs",
    "storage/ring_buffer.rs": "src/storage/ring_buffer.rs",
}
TESTED = {"socket/tcp.rs", "storage/assembler.rs", "storage/ring_buffer.rs",
          "socket/tcp/congestion/reno.rs", "socket/tcp/congestion/cubic.rs"}
def fixed_tests(t):
    """[perf] The test edits the port's fixes call for, as the upstream patches make them
    (docs/ghost-log/smoltcp/upstream-patches/): TCP-13's fixtures set the new SND.MAX field wherever they set
    SND.NXT (seven sites, tcp13.patch); TCP-10's close in SYN-RECEIVED waits for the SYN's ACK (tcp10.patch).
    No other patch touches a test."""
    t, n = re.subn(r"^(\s*)s\.remote_last_seq = ([^;]+);([^\n]*)\n", r"\1s.remote_last_seq = \2;\3\n\1s.remote_max_seq = \2;\n", t, flags=re.M)
    assert n == 7, "TCP-13 fixtures: %d sites" % n
    a = "        s.close();\n        assert_eq!(s.state, State::FinWait1);\n    }\n"
    b = ("        s.close();\n        // The FIN waits until our SYN is acknowledged (RFC 9293 §3.10.4).\n"
         "        assert_eq!(s.state, State::SynReceived);\n        assert!(s.close_pending);\n    }\n")
    i = t.index("fn test_syn_received_close()")
    assert t[i:].find(a) != -1 and t[i:].find(a) < 200, "TCP-10 test"
    return t[:i] + t[i:].replace(a, b, 1)

for src, dst in FILES.items():
    s = remap(open(P + "/" + src).read())
    o = ORIG + "/" + dst
    if src in TESTED and re.search(TEST_HDR, open(o).read()):
        t = test_module(o)
        if src == "socket/tcp.rs":
            s = s.rstrip("\n") + "\n\n// [N6 fork] the original's unit tests, verbatim but for the edits the fixes call for\n" + fixed_tests(t)
        else:
            s = s.rstrip("\n") + "\n\n// [N6 fork] the original's unit tests, verbatim\n" + t
    open(F + "/" + dst, "w").write(s)

# the spec, as `crate::protocol::Tcp`
os.makedirs(F + "/src/protocol", exist_ok=True)
shutil.copytree(ROOT + "/src/protocol/Tcp", F + "/src/protocol/Tcp")
# [perf] the ghost-log library the port and the spec name (N10, A18; self-contained: its modules import only each
# other), as openraft's fork mounts it
LIB = sorted(f[:-3] for f in os.listdir(ROOT + "/src/protocol") if f.startswith("ghost_log_") and f.endswith(".rs"))
for m in LIB:
    shutil.copy(ROOT + "/src/protocol/" + m + ".rs", F + "/src/protocol/" + m + ".rs")
open(F + "/src/protocol/mod.rs", "w").write("//! [N6 fork] the spec the TCP socket's ghost code refines\n#[allow(non_snake_case)]\npub mod Tcp;\n"
                                            + "".join("pub mod %s;\n" % m for m in LIB))

lib = open(F + "/src/lib.rs").read()
lib = lib.replace("pub mod socket;", "pub mod socket;\n/// [N6 fork] the spec the verified TCP socket refines\n#[allow(non_snake_case, unused_imports, dead_code)]\npub mod protocol;", 1)
open(F + "/src/lib.rs", "w").write(lib)

c = open(F + "/Cargo.toml").read()
c = c.replace("[dependencies]\n", "[dependencies]\nvstd = { git = \"https://github.com/verus-lang/verus.git\", rev = \"fc7d32e1d9917d31dda119e5742286b10c0ffcd6\" }\n", 1)
open(F + "/Cargo.toml", "w").write(c)
print("ok layout")
