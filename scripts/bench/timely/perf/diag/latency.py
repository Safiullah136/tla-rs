#!/usr/bin/env python3
"""[perf diagnostic] openloop latency of the original, the fork and its variants (make_variants.py), interleaved,
pinned. Usage: latency.py OUT.csv DURATION_S REPS ROOT"""
import csv, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import run_bench as rb
T = sys.argv[4]  # holds orig/timely, fork/timely and the variants' builds (make_variants.py)
B = {'orig': T+'/orig/timely/target/release/examples', 'fork': T+'/fork/timely/target/release/examples',
     'ms': T+'/ms/target/release/examples', 'sv': T+'/sv/target/release/examples', 'sv2': T+'/sv2/target/release/examples'}
rb.OL_DUR = int(sys.argv[2]) if len(sys.argv) > 2 else 3
out = csv.writer(open(sys.argv[1], 'w')); out.writerow(['workers', 'rate', 'build', 'rep', 'status', 'p50_ns', 'p99_ns'])
for w, cpus in [(1, '40'), (4, '40-43'), (16, '40-55')]:
    for rate in (16000000,):
        for rep in range(int(sys.argv[3]) if len(sys.argv) > 3 else 3):
            order = list(B) if rep % 2 == 0 else list(reversed(B))
            for b in order:
                r = rb.run(B[b] + '/openloop', '%d %d' % (rate, rb.OL_DUR), w, cpus, 'ol', False)
                out.writerow([w, rate, b, rep, r['status'], r.get('p50_ns'), r.get('p99_ns')])
                print(w, b, rep, r['status'], r.get('p50_ns'), r.get('p99_ns'), flush=True)
