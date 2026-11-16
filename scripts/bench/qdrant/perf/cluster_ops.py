#!/usr/bin/env python3
"""[QD7-4] Consensus operations on a running three-node cluster, timed at the client (perf.md §4): each operation is a
REST call to node 1 that returns once the operation is committed and applied there. Prints one line per operation:
`OP name median_ms p90_ms n`.
  cluster_ops.py HTTP_PORT N"""
import json, statistics, sys, time, urllib.request

port, n = int(sys.argv[1]), int(sys.argv[2])
base = f"http://127.0.0.1:{port}"


def call(method, path, body=None):
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(base + path, data=data, method=method, headers={"Content-Type": "application/json"})
    t0 = time.perf_counter()
    with urllib.request.urlopen(req, timeout=60) as r:
        out = json.loads(r.read() or b"{}")
    return time.perf_counter() - t0, out


def wait_transfers_done(name):
    while True:
        _, info = call("GET", f"/collections/{name}/cluster")
        if not info["result"].get("shard_transfers"):
            return
        time.sleep(0.01)


times = {}
def rec(k, t):
    times.setdefault(k, []).append(t * 1000)


_, cluster = call("GET", "/cluster")
peers = sorted(int(p) for p in cluster["result"]["peers"])
for i in range(n):
    name = f"bench-{i}"
    t, _ = call("PUT", f"/collections/{name}", {"vectors": {"size": 4, "distance": "Cosine"}, "shard_number": 6, "replication_factor": 2})
    rec("create_collection_6x2", t)
    t, _ = call("PATCH", f"/collections/{name}", {"optimizers_config": {"indexing_threshold": 10000 + i}})
    rec("update_collection", t)
    t, _ = call("POST", "/collections/aliases", {"actions": [{"create_alias": {"collection_name": name, "alias_name": f"a-{i}"}}]})
    rec("create_alias", t)
    _, info = call("GET", f"/collections/{name}/cluster")
    local = info["result"]["local_shards"]
    if local:
        shard = local[0]["shard_id"]
        holders = {info["result"]["peer_id"]} | {r["peer_id"] for r in info["result"]["remote_shards"] if r["shard_id"] == shard}
        free = [p for p in peers if p not in holders]
        if free:
            t, _ = call("POST", f"/collections/{name}/cluster",
                        {"replicate_shard": {"shard_id": shard, "from_peer_id": info["result"]["peer_id"], "to_peer_id": free[0]}})
            rec("replicate_shard_start", t)
            t0 = time.perf_counter(); wait_transfers_done(name); rec("replicate_shard_done", time.perf_counter() - t0 + t)
            t, _ = call("POST", f"/collections/{name}/cluster", {"drop_replica": {"shard_id": shard, "peer_id": free[0]}})
            rec("drop_replica", t)
    t, _ = call("DELETE", f"/collections/{name}")
    rec("delete_collection", t)
for k, v in times.items():
    v = sorted(v)
    print(f"OP {k} {statistics.median(v):.2f} {v[int(len(v) * 0.9)]:.2f} {len(v)}")
