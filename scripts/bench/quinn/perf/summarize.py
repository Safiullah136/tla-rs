"""[Q6] Summarize run_local.sh output: per configuration, the median over rounds for the original and the fork, the
fork/original ratio, and the spread (min-max over rounds, as % of the median). Usage: summarize.py OUT"""
import sys, os, re, glob, statistics as st
OUT = sys.argv[1]
VARIANTS = ("orig", "fork", "origq") if len(sys.argv) > 2 and sys.argv[2] == "control" else ("orig", "fork")
def bulk(path, which):
    s = open(path).read()
    sec = s.split("Overall %s stats:" % which)
    if len(sec) < 2: return None
    m = re.search(r"Transferred (\d+) bytes on (\d+) streams in ([\d.]+)(ms|s) \(([\d.]+) MiB/s\)", sec[1])
    if not m: return None
    t = float(m.group(3)) / (1000 if m.group(4) == "ms" else 1)
    return float(m.group(5)), t
def perf(path):
    s = open(path).read()
    rps = re.search(r"RPS: ([\d.]+)", s)
    avg = re.search(r"AVG\s*│[^│]*│[^|│]*[|│][^│]*│\s*([\d.]+) Mb/s\s*│\s*([\d.]+) Mb/s", s)
    return (float(rps.group(1)) if rps else None, float(avg.group(1)) if avg else None, float(avg.group(2)) if avg else None)
def g1(path):
    return {m.group(1): float(m.group(2).replace(",", "")) for m in re.finditer(r"test (\w+)\s+\.\.\. bench:\s+([\d,]+) ns/iter", open(path).read())}
rows = []
def add(name, unit, better, f):
    vals = {}
    for v in VARIANTS:
        xs = [x for x in (f(p) for p in sorted(glob.glob(os.path.join(OUT, "%s-%s-*.log" % (name.split(":")[0], v))))) if x is not None]
        vals[v] = xs
    if not vals["orig"] or not vals["fork"]: return
    mo, mf = st.median(vals["orig"]), st.median(vals["fork"])
    spread = lambda xs, m: 100 * (max(xs) - min(xs)) / m if m else 0
    row = (name, unit, better, len(vals["orig"]), mo, mf, mf / mo if mo else float("nan"), spread(vals["orig"], mo), spread(vals["fork"], mf))
    if "origq" in vals and vals["origq"]:
        mq = st.median(vals["origq"]); row = row + (mq, mq / mo, spread(vals["origq"], mq))
    rows.append(row)
for n in ("b1", "b2", "b3"): add(n, "MiB/s down", "higher", lambda p: (bulk(p, "download") or (None,))[0])
add("b4", "s (download section)", "lower", lambda p: (bulk(p, "download") or (None, None))[1])
add("b5", "MiB/s up", "higher", lambda p: (bulk(p, "upload") or (None,))[0])
add("p1", "Mb/s down (avg)", "higher", lambda p: perf(p)[2])
add("p2", "requests/s", "higher", lambda p: perf(p)[0])
add("p3", "Mb/s up (avg)", "higher", lambda p: perf(p)[1])
for b in ("large_data_1_stream", "large_data_10_streams", "small_data_1_stream", "small_data_100_streams"):
    add("g1:" + b, "ns/iter", "lower", lambda p, b=b: g1(p).get(b))
if len(VARIANTS) == 3:
    print("| Config | Measure | Better | Rounds | Original | Fork | Fork/orig | Spread orig | Spread fork | Orig+vstd/spec | Ratio to orig | Spread |")
    print("|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        if len(r) == 12: print("| %s | %s | %s | %d | %.4g | %.4g | %.3f | %.0f%% | %.0f%% | %.4g | %.3f | %.0f%% |" % r)
else:
    print("| Config | Measure | Better | Rounds | Original (median) | Fork (median) | Fork/orig | Spread orig | Spread fork |")
    print("|---|---|---|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        print("| %s | %s | %s | %d | %.4g | %.4g | %.3f | %.0f%% | %.0f%% |" % r[:9])
