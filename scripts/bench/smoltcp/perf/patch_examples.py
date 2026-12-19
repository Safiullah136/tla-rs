#!/usr/bin/env python3
"""[perf S2, S3] Make upstream's two benchmark examples configurable for the grid (docs/ghost-log/smoltcp/perf.md),
in a smoltcp crate (the original or the fork; the same edits to both). Every edit is an exact replacement,
checked to apply once, so a different upstream file fails loudly.

Both examples read, from the environment:
- `BUF`: each socket's receive and transmit buffer (upstream: 65536 in loopback_benchmark, 65535 in benchmark);
- `CC`: the congestion controller, `none`, `reno` or `cubic` (default `cubic`), set on every socket, so that
  the two builds run the same controller whatever their default (NT3);
- `DURATION` (seconds; unset = upstream's fixed amount) and `WARMUP` (default 2): with `DURATION` set the run
  lasts `WARMUP + DURATION` seconds and only the last `DURATION` are measured.
They print one line `CSV,` + fields (see `perf_report`): bytes and seconds in the window, Gb/s, and the CPU time
of the thread that runs smoltcp in the window (`/proc/thread-self/schedstat`, nanoseconds).
`benchmark`'s client thread (Linux's TCP stack through std::net) measures the window; the smoltcp thread reads
its own CPU time when the window opens and when it closes.

Usage: patch_examples.py CRATE_DIR"""
import sys

C = sys.argv[1]

HELPERS = r'''
// [perf] the study's parameters and report (docs/ghost-log/smoltcp/perf.md), the same in both builds
fn perf_var(k: &str, d: usize) -> usize {
    std::env::var(k).ok().and_then(|s| s.parse().ok()).unwrap_or(d)
}
fn perf_timed() -> bool {
    std::env::var("DURATION").is_ok()
}
fn perf_cc(s: &mut tcp::Socket) {
    let cc = std::env::var("CC").unwrap_or_else(|_| "cubic".into());
    s.set_congestion_control(match cc.as_str() {
        "none" => tcp::CongestionControl::None,
        "reno" => tcp::CongestionControl::Reno,
        "cubic" => tcp::CongestionControl::Cubic,
        x => panic!("CC {x}?"),
    });
}
/// This thread's CPU time (user and system), nanoseconds.
fn perf_cpu_ns() -> u64 {
    let s = std::fs::read_to_string("/proc/thread-self/schedstat").expect("schedstat");
    s.split_whitespace().next().unwrap().parse().unwrap()
}
fn perf_report(mode: &str, bytes: u64, nanos: u64, cpu_ns: u64) {
    let secs = nanos as f64 / 1e9;
    println!("# fields: mode,buf,cc,bytes,secs,gbps,cpu_s,cpu_ns_per_byte");
    println!(
        "CSV,{},{},{},{},{:.4},{:.4},{:.4},{:.4}",
        mode,
        perf_var("BUF", 0),
        std::env::var("CC").unwrap_or_else(|_| "cubic".into()),
        bytes,
        secs,
        bytes as f64 * 8.0 / secs / 1e9,
        cpu_ns as f64 / 1e9,
        cpu_ns as f64 / bytes as f64
    );
}
'''

def sub(s, a, b, n=1):
    assert s.count(a) == n, (a, s.count(a))
    return s.replace(a, b)

# ---- S2: loopback_benchmark.rs --------------------------------------------------------------------------
p = C + "/examples/loopback_benchmark.rs"
s = open(p).read()
s = sub(s, "tcp::SocketBuffer::new(vec![0; 65536])", 'tcp::SocketBuffer::new(vec![0; perf_var("BUF", 65536)])', 4)
s = sub(s, "        tcp::Socket::new(tcp_rx_buffer, tcp_tx_buffer)\n",
        "        let mut s = tcp::Socket::new(tcp_rx_buffer, tcp_tx_buffer);\n        perf_cc(&mut s);\n        s\n", 2)
s = sub(s, "    let mut processed = 0;\n    while processed < 1024 * 1024 * 1024 {\n",
        "    let mut processed = 0;\n"
        "    // [perf] timed mode: run WARMUP + DURATION seconds, measure the last DURATION\n"
        "    let (perf_t0, perf_warm, perf_end) = (std::time::Instant::now(), perf_var(\"WARMUP\", 2) as f64,\n"
        "        perf_var(\"WARMUP\", 2) as f64 + perf_var(\"DURATION\", 0) as f64);\n"
        "    let mut perf_win: Option<(std::time::Instant, usize, u64)> = None;\n"
        "    while if perf_timed() { perf_t0.elapsed().as_secs_f64() < perf_end } else { processed < 1024 * 1024 * 1024 } {\n"
        "        if perf_timed() && perf_win.is_none() && perf_t0.elapsed().as_secs_f64() >= perf_warm {\n"
        "            perf_win = Some((std::time::Instant::now(), processed, perf_cpu_ns()));\n"
        "        }\n")
s = sub(s, "    let duration = Instant::now() - start_time;\n",
        "    if let Some((w0, b0, c0)) = perf_win {\n"
        "        perf_report(\"loopback\", (processed - b0) as u64, w0.elapsed().as_nanos() as u64, perf_cpu_ns() - c0);\n"
        "        return;\n"
        "    }\n"
        "    let duration = Instant::now() - start_time;\n")
open(p, "w").write(s.rstrip("\n") + "\n" + HELPERS)

# ---- S3: benchmark.rs ------------------------------------------------------------------------------------
p = C + "/examples/benchmark.rs"
s = open(p).read()
s = sub(s, "const AMOUNT: usize = 1_000_000_000;\n",
        "// [perf] upstream's fixed amount, or (timed mode) as much as the window takes\n"
        "fn amount() -> usize {\n    if perf_timed() { usize::MAX / 2 } else { 1_000_000_000 }\n}\n")
s = s.replace("AMOUNT", "amount()")
s = sub(s, "use std::sync::atomic::{AtomicBool, Ordering};\n",
        "use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};\n")
# the client: in timed mode, measure the window and hand it to the smoltcp thread
s = sub(s, "    let mut processed = 0;\n    while processed < amount() {\n",
        "    let mut processed = 0;\n"
        "    let (perf_t0, perf_warm, perf_end) = (std::time::Instant::now(), perf_var(\"WARMUP\", 2) as f64,\n"
        "        perf_var(\"WARMUP\", 2) as f64 + perf_var(\"DURATION\", 0) as f64);\n"
        "    let mut perf_win: Option<(std::time::Instant, usize)> = None;\n"
        "    while processed < amount() {\n"
        "        if perf_timed() {\n"
        "            let e = perf_t0.elapsed().as_secs_f64();\n"
        "            if perf_win.is_none() && e >= perf_warm {\n"
        "                perf_win = Some((std::time::Instant::now(), processed));\n"
        "                WINDOW_OPEN.store(true, Ordering::SeqCst);\n"
        "            }\n"
        "            if e >= perf_end {\n"
        "                let (w0, b0) = perf_win.unwrap();\n"
        "                WIN_BYTES.store((processed - b0) as u64, Ordering::SeqCst);\n"
        "                WIN_NANOS.store(w0.elapsed().as_nanos() as u64, Ordering::SeqCst);\n"
        "                break;\n"
        "            }\n"
        "        }\n")
s = sub(s, "    println!(\"throughput: {:.3} Gbps\", amount() as f64 / elapsed / 0.125e9);\n",
        "    if !perf_timed() {\n        println!(\"throughput: {:.3} Gbps\", amount() as f64 / elapsed / 0.125e9);\n    }\n")
s = sub(s, "static CLIENT_DONE: AtomicBool = AtomicBool::new(false);\n",
        "static CLIENT_DONE: AtomicBool = AtomicBool::new(false);\n"
        "// [perf] the measured window, from the client thread\n"
        "static WINDOW_OPEN: AtomicBool = AtomicBool::new(false);\n"
        "static WIN_BYTES: AtomicU64 = AtomicU64::new(0);\n"
        "static WIN_NANOS: AtomicU64 = AtomicU64::new(0);\n")
s = sub(s, "tcp::SocketBuffer::new(vec![0; 65535])", 'tcp::SocketBuffer::new(vec![0; perf_var("BUF", 65535)])', 4)
for k in ("1", "2"):
    s = sub(s, "    let tcp%s_socket = tcp::Socket::new(tcp%s_rx_buffer, tcp%s_tx_buffer);\n" % (k, k, k),
            "    let mut tcp%s_socket = tcp::Socket::new(tcp%s_rx_buffer, tcp%s_tx_buffer);\n    perf_cc(&mut tcp%s_socket);\n" % (k, k, k, k))
s = sub(s, "    let mode = match matches.free[0].as_ref() {\n",
        "    let perf_mode = matches.free[0].clone();\n    let mode = match matches.free[0].as_ref() {\n")
s = sub(s, "    let mut processed = 0;\n    while !CLIENT_DONE.load(Ordering::SeqCst) {\n",
        "    let mut processed = 0;\n"
        "    let mut perf_cpu0: Option<u64> = None;\n"
        "    while !CLIENT_DONE.load(Ordering::SeqCst) {\n"
        "        if perf_cpu0.is_none() && WINDOW_OPEN.load(Ordering::Relaxed) {\n"
        "            perf_cpu0 = Some(perf_cpu_ns());\n"
        "        }\n")
assert s.rstrip().endswith("}"), "benchmark.rs: main's end"
i = s.rstrip().rfind("}")
s = (s[:i] + "    if let Some(c0) = perf_cpu0 {\n"
     "        perf_report(&perf_mode, WIN_BYTES.load(Ordering::SeqCst), WIN_NANOS.load(Ordering::SeqCst), perf_cpu_ns() - c0);\n"
     "    }\n}\n")
open(p, "w").write(s + HELPERS)
print("ok examples:", C)
