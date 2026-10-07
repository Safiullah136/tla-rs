#!/usr/bin/env python3
"""Run identical decoded traces through pinned native smoltcp and its Verus port.

The original checkout is read-only. A disposable copy adds only an observer
module; native protocol, storage, and serial implementations are unchanged.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LOCAL, REMOTE, PORT, SPORT = 3232235777, 3232235778, 80, 40000
SPACE = 1 << 32
FEATURES = "std,medium-ip,proto-ipv4,socket-tcp,assembler-max-segment-count-4"


def command(argv, *, cwd=None, env=None, input=None):
    result = subprocess.run([str(a) for a in argv], cwd=cwd, env=env,
                            input=input, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f"command failed ({result.returncode}): {' '.join(map(str, argv))}\n"
                           + result.stdout + result.stderr)
    return result.stdout


def segment(seq, data=b"", *, control="None", ack=10001, time=20, window=64,
            src=REMOTE, sport=SPORT, dst=LOCAL, dport=PORT):
    return (f"SEG {time} {src} {sport} {dst} {dport} {seq % SPACE} "
            f"{'-' if ack is None else ack % SPACE} {control} {window} {data.hex() or '-'}")


def handshake(*, capacity=64, isn=20000):
    return [f"INIT {capacity} 64 {LOCAL} {PORT} {REMOTE} {SPORT} 10000", "LISTEN",
            segment(isn, control="Syn", ack=None, time=0), "DISPATCH 0",
            segment(isn + 1, time=10)]


def scenarios():
    cases = {
        "synchronized-syn-815": handshake() + [segment(20001, control="Syn", time=100)],
        "listener-rst-851-fixed": handshake()[:2] + [segment(20001, control="Rst", ack=None)],
        "in-window-nonexact-rst": handshake() + [segment(20002, control="Rst", ack=None)],
        "out-of-window-rst": handshake() + [segment(20100, control="Rst", ack=None)],
        "exact-rst": handshake() + [segment(20001, control="Rst", ack=None)],
        "unsent-ack": handshake() + ["SEND 616263", segment(20001, ack=10004)],
        "transmitted-ack-control": handshake() + ["SEND 616263", "DISPATCH 11", segment(20001, ack=10004)],
        "active-open": handshake()[:1] + ["CONNECT", "DISPATCH 0",
            segment(20000, control="Syn", time=10), "SEND 616263", "DISPATCH 11",
            segment(20001, ack=10004)],
        "simultaneous-open": handshake()[:1] + ["CONNECT", "DISPATCH 0",
            segment(20000, control="Syn", ack=None, time=10), "DISPATCH 11",
            segment(20001)],
        "simultaneous-close": handshake() + ["CLOSE", "DISPATCH 20",
            segment(20001, control="Fin", time=30), segment(20002, ack=10002, time=40)],
        "last-ack": handshake() + [segment(20001, control="Fin"), "CLOSE",
            "DISPATCH 30", segment(20002, ack=10002, time=40)],
        "syn-received-rst": handshake()[:4] + [segment(20001, control="Rst", ack=None)],
        "abort": handshake() + ["ABORT", "DISPATCH 20"],
        "challenge-throttle": handshake() + [segment(20001, ack=10002, time=t) for t in (20,21,1030)],
        "zero-window-probe": handshake() + [segment(20001, window=0, time=11), "SEND 616263",
            "DISPATCH 1012", "DISPATCH 1013"],
        "retransmission": handshake() + ["SEND 616263646566", "DISPATCH 11",
            "DISPATCH 2011", "DISPATCH 2012", segment(20001, ack=10007, time=3000)],
        "overlap": handshake() + [segment(20001, b"abcd"), "RECV 2", segment(20003, b"cdef"), "RECV 4"],
        "gap-fill": handshake() + [segment(20005, b"efgh"), segment(20001, b"abcd"), "RECV 8"],
        "hole-exhaustion": handshake(capacity=32) + [segment(20001+i, bytes([i])) for i in (1,3,5,7,9)]
                           + [segment(20001, b"\x00"), "RECV 2"],
        "fin-unread": handshake() + [segment(20001, b"abc"), segment(20004, control="Fin"), "RECV 3", "RECV 1"],
        "fin-data": handshake() + [segment(20001, b"abc", control="Fin"), "RECV 3", "RECV 1"],
        "post-fin-data": handshake() + [segment(20001, control="Fin"), segment(20002, b"abc"), "RECV 3"],
        "zero-window": handshake(capacity=4) + [segment(20001, b"abcd"), "DISPATCH 21",
                        segment(20005, b"e", time=22), segment(20005, b"e", time=23), "RECV 4"],
        "sequence-wrap": handshake(isn=SPACE-3) + [segment(SPACE-2, b"abcd"), "RECV 4"],
        "close": handshake() + ["CLOSE", "DISPATCH 20", segment(20001, ack=10002),
                                 segment(20001, control="Fin", ack=10002), "DISPATCH 30"],
        "ownership": handshake() + [segment(20001, b"x", sport=SPORT+1),
                                    segment(20001, b"x", dst=LOCAL+1), segment(20001, b"x")],
    }
    serial = handshake()[:1]
    for a,b in [(0,0),(0,SPACE-1),(SPACE-1,0),(0,1),(1,0),(0,SPACE//2),(SPACE//2,0)]:
        serial.append(f"SERIAL {a} {b}")
    cases["serial-boundaries"] = serial
    peer = bytes(range(32))
    for seed in range(24):
        rng = random.Random(seed)
        trace = handshake(capacity=64, isn=SPACE-17 if seed % 2 else 20000)
        base = SPACE-16 if seed % 2 else 20001
        for step in range(40):
            offset = rng.randrange(32)
            end = min(32, offset + rng.randrange(1,9))
            trace.append(segment(base+offset, peer[offset:end], time=30+step))
        trace += [segment(base, peer, time=100), "RECV 32"]
        cases[f"reorder-overlap-{seed:02}"] = trace
    return cases


def build_native(work):
    original = ROOT / "third_party/smoltcp"
    pin = dict(line.split("=",1) for line in (ROOT / "third_party/smoltcp.lock").read_text().splitlines())
    native = work / "native"
    if (original / ".git").exists():
        if command(["git","rev-parse","HEAD"], cwd=original).strip() != pin["commit"]:
            raise RuntimeError("native checkout does not match smoltcp.lock")
        shutil.copytree(original, native, ignore=shutil.ignore_patterns(".git", "target"))
    else:
        # Some private worktrees carry a read-only source export, not a nested
        # Git checkout. Fetch a separate reference; never mutate that export.
        command(["git","clone","--filter=blob:none","--no-checkout",pin["url"],native])
        command(["git","checkout","--detach",pin["commit"]], cwd=native)
    hashes = {}
    for name in ("src/socket/tcp.rs", "src/wire/tcp.rs", "src/storage/assembler.rs", "src/storage/ring_buffer.rs"):
        src = (native/name).read_bytes()
        if (original/name).read_bytes() != src:
            raise RuntimeError(f"source export differs from pinned native source {name}")
        hashes[name] = hashlib.sha256(src).hexdigest()
    tcp = native / "src/socket/tcp.rs"
    src = tcp.read_bytes()
    tcp.write_bytes(src + f'\n#[cfg(test)]\n#[path = "{HERE / "native.rs"}"]\nmod ghost_log_observer;\n'.encode())
    if not tcp.read_bytes().startswith(src):
        raise RuntimeError("observer changed native handler bytes")
    output = command(["cargo", "test", "--lib", "--no-run", "--no-default-features", "--features", FEATURES,
                      "--message-format=json"], cwd=native)
    artifacts = [json.loads(row) for row in output.splitlines() if row.startswith("{")]
    executables = [a["executable"] for a in artifacts if a.get("reason")=="compiler-artifact"
                   and a.get("executable") and a.get("profile",{}).get("test")]
    if len(executables) != 1:
        raise RuntimeError(f"expected one native library test executable, got {executables}")
    return Path(executables[0]), pin["commit"], hashes


def compare(name, trace, native, port, work):
    vector = work / f"{name}.txt"
    output = work / f"{name}.jsonl"
    text = "\n".join(trace) + "\n"
    vector.write_text(text)
    env = dict(os.environ, SMOLTCP_VECTOR=str(vector), SMOLTCP_OUTPUT=str(output))
    command([native, "socket::tcp::ghost_log_observer::run_vectors", "--exact", "--nocapture"], env=env)
    rows = [json.loads(line) for line in output.read_text().splitlines()]
    if len(rows) != len(trace):
        raise AssertionError(f"{name}: native returned {len(rows)} rows for {len(trace)} commands")
    if port:
        other = [json.loads(line) for line in command([port], input=text).splitlines()]
        if len(other) != len(rows):
            raise AssertionError(f"{name}: port returned {len(other)} rows, native {len(rows)}")
        for index, (left,right) in enumerate(zip(rows,other)):
            if left != right:
                differences = {k:[left.get(k),right.get(k)] for k in left.keys()|right.keys() if left.get(k)!=right.get(k)}
                raise AssertionError(f"{name} step {index}: {trace[index]}\n" + json.dumps(differences,indent=2))
    return rows


def rfc_witnesses(results):
    syn = results["synchronized-syn-815"][-1]
    assert syn["state"] == "Established" and syn["replies"] == [], "#815 pin behavior changed"
    listener = results["listener-rst-851-fixed"][-1]
    assert listener["accepted"] is False and listener["state"] == "Listen", "#851 regression"
    rst = results["in-window-nonexact-rst"][-1]
    assert rst["state"] == "Closed", "nonexact RST pin behavior changed"
    stale = results["out-of-window-rst"][-1]
    assert stale["state"] == "Established" and stale["replies"] == []
    assert results["exact-rst"][-1]["state"] == "Closed"
    queued = results["unsent-ack"]
    before, after = queued[-2:]
    assert before["tx"] == "616263" and before["remote_last_seq"] == 10001
    assert after["tx"] == "" and after["local_seq_no"] == 10004 and after["remote_last_seq"] == 10004
    transmitted = results["transmitted-ack-control"]
    assert transmitted[-2]["replies"][0][-1] == "616263" and transmitted[-1]["tx"] == ""
    assert results["gap-fill"][-1]["result"] == b"abcdefgh".hex()
    assert results["overlap"][-1]["result"] == b"cdef".hex()
    assert results["sequence-wrap"][-1]["result"] == b"abcd".hex()
    assert results["fin-data"][-2]["result"] == b"abc".hex()
    assert results["fin-unread"][-2]["result"] == b"abc".hex()
    post_fin = results["post-fin-data"]
    assert post_fin[-3]["rx_fin_received"] and post_fin[-3]["rx"] == ""
    assert post_fin[-2]["rx"] == "616263" and post_fin[-1]["result"] == "616263"
    assert results["active-open"][-1]["state"] == "Established" and results["active-open"][-1]["tx"] == ""
    assert results["simultaneous-open"][-1]["state"] == "Established"
    assert results["simultaneous-close"][-1]["state"] == "TimeWait"
    assert results["last-ack"][-1]["state"] == "Closed"
    return {
        "815_synchronized_SYN": {"native":syn,
            "required":"Selected RFC 5961 §4.2 SYN protection: challenge ACK; RFC 9293 §3.10.7.4"},
        "851_listener_RST": {"status":"fixed at pin", "native":listener},
        "nonexact_in_window_RST": {"native":rst,
            "profile":"RFC 5961 §3.2 reset mitigation; optional in RFC 9293",
            "required":"With this selected mitigation: challenge ACK, do not close"},
        "ACK_of_unsent_queue": {"before":before,"after":after,
            "required":"ACK > SND.NXT: send ACK, discard segment, retain queue; RFC 9293 §3.10.7.4"},
        "text_after_FIN": {"before":post_fin[-3],"after":post_fin[-2],"read":post_fin[-1],
            "required":"CLOSE-WAIT: ignore segment text; RFC 9293 §3.10.7.4"},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default=os.environ.get("VERUS","verus"))
    parser.add_argument("--port-binary", type=Path)
    parser.add_argument("--native-only", action="store_true", help="run original witnesses while integrating the port")
    parser.add_argument("--output", type=Path, default=Path("/tmp/smoltcp-conformance-report.json"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="smoltcp-conformance-") as directory:
        work = Path(directory)
        native, pin, hashes = build_native(work)
        port = None if args.native_only else args.port_binary
        if not args.native_only and port is None:
            port = work / "port"
            command([args.verus,"--compile","--triggers-mode","silent","-V","spinoff-all",ROOT / "src/ports/smoltcp/driver.rs","-o",port], cwd=ROOT)
        results = {}
        for name, trace in scenarios().items():
            results[name] = compare(name,trace,native,port,work)
        witnesses = rfc_witnesses(results)
        report = {"pin":pin,"source_sha256":hashes,"differential":port is not None,
                  "scenarios":len(results),"commands":sum(map(len,results.values())),"witnesses":witnesses}
        args.output.write_text(json.dumps(report,indent=2)+"\n")
        print(json.dumps({k:v for k,v in report.items() if k not in ("witnesses","source_sha256")},sort_keys=True))
        print("RFC witnesses: synchronized SYN silent drop; nonexact RST closes; unsent ACK dequeues data; text after FIN; #851 fixed")
        print(f"report: {args.output}")


if __name__ == "__main__":
    main()
