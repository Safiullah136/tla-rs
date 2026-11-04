#!/usr/bin/env python3
"""End-to-end witnesses of D1 and D2 (docs/ghost-log/delta-rs/findings.md) with the released Python package.

Writer A reaches the S3-compatible server through fault_proxy.py; writer B (OPTIMIZE, DELETE, the other creator)
goes to the server directly. Real Parquet data, real `write_deltalake`, `optimize.compact`, `delete` and
`DeltaTable.create`; object_store's own retry turns the proxy's 503 into AlreadyExists.

Usage: scenarios.py <proxy port> <server port> [scenario ...]
"""

import json
import multiprocessing as mp
import os
import sys
import time
import urllib.request

import boto3
import deltalake
import pyarrow as pa
from deltalake import DeltaTable, write_deltalake

PROXY_PORT, SERVER_PORT = int(sys.argv[1]), int(sys.argv[2])
PROXY = f"http://127.0.0.1:{PROXY_PORT}"
SERVER = f"http://127.0.0.1:{SERVER_PORT}"
BUCKET = "witness"


def opts(endpoint):
    return {
        "AWS_ENDPOINT_URL": endpoint,
        "AWS_ALLOW_HTTP": "true",
        "AWS_ACCESS_KEY_ID": "testing",
        "AWS_SECRET_ACCESS_KEY": "testing",
        "AWS_REGION": "us-east-1",
    }


def ids(lo, hi):
    return pa.table({"id": pa.array(range(lo, hi), pa.int64())})


def ctl(path):
    with urllib.request.urlopen(urllib.request.Request(PROXY + path, method="POST"), timeout=10) as r:
        return r.read().decode()


def wait_for(phase, timeout=60):
    deadline = time.time() + timeout
    while time.time() < deadline:
        with urllib.request.urlopen(PROXY + "/__ctl/state", timeout=10) as r:
            if r.read().decode() == phase:
                return
        time.sleep(0.05)
    raise TimeoutError(phase)


def s3():
    return boto3.client("s3", endpoint_url=SERVER, region_name="us-east-1",
                        aws_access_key_id="testing", aws_secret_access_key="testing")


def log(name):
    """[(version, operation, [(add path, numRecords)], [removed paths])]"""
    c = s3()
    keys = sorted(o["Key"] for o in c.list_objects_v2(Bucket=BUCKET, Prefix=f"{name}/_delta_log/")["Contents"]
                  if o["Key"].endswith(".json"))
    out = []
    for k in keys:
        op, adds, removes = "", [], []
        for line in c.get_object(Bucket=BUCKET, Key=k)["Body"].read().decode().splitlines():
            j = json.loads(line)
            if "commitInfo" in j:
                op = j["commitInfo"].get("operation", "")
            if "add" in j:
                n = json.loads(j["add"].get("stats") or "{}").get("numRecords")
                adds.append((j["add"]["path"][-14:], n))
            if "remove" in j:
                removes.append(j["remove"]["path"][-14:])
        v = int(k.rsplit("/", 1)[1].split(".")[0])
        print(f"  log v{v}: {op:<12} add {adds} remove {removes}")
        out.append((v, op, adds, removes))
    return out


def uri(name):
    return f"s3://{BUCKET}/{name}"


def table(name, endpoint=SERVER):
    return DeltaTable(uri(name), storage_options=opts(endpoint))


def column(name, col="id"):
    return table(name).to_pyarrow_table().column(col).to_pylist()


# Writer A runs in its own process, so that a held request cannot hold this interpreter.
def writer_a(kind, name, q):
    try:
        o = opts(PROXY)
        if kind == "append":
            write_deltalake(uri(name), ids(100, 110), mode="append", storage_options=o)
            q.put(("ok", DeltaTable(uri(name), storage_options=opts(SERVER)).version()))
        elif kind == "delete-all":
            DeltaTable(uri(name), storage_options=o).delete("id >= 0")
            q.put(("ok", None))
        elif kind == "overwrite":
            write_deltalake(uri(name), ids(100, 110), mode="overwrite", storage_options=o)
            q.put(("ok", DeltaTable(uri(name), storage_options=opts(SERVER)).version()))
        elif kind == "delete-no-predicate":
            DeltaTable(uri(name), storage_options=o).delete()
            q.put(("ok", None))
        elif kind.startswith("create-"):
            DeltaTable.create(uri(name), schema=pa.schema([("id", pa.int64())]), mode=kind[len("create-"):],
                              storage_options=o)
            q.put(("ok", None))
    except Exception as e:  # noqa: BLE001 - the error is the observation
        q.put(("err", f"{type(e).__name__}: {e}"))


def start_a(kind, name):
    q = mp.get_context("spawn").Queue()
    p = mp.get_context("spawn").Process(target=writer_a, args=(kind, name, q))
    p.start()
    return p, q


def finish_a(p, q):
    r = q.get(timeout=120)
    p.join(timeout=60)
    print(f"  writer A was told: {r}")
    return r


def commit_key(name, v):
    return f"{name}/_delta_log/{v:020}.json"


def w1():
    """One append whose PUT of v1 is applied but answered 503."""
    write_deltalake(uri("w1"), ids(0, 10), storage_options=opts(SERVER))
    ctl(f"/__ctl/arm?key={commit_key('w1', 1)}&mode=after")
    r = finish_a(*start_a("append", "w1"))
    lg = log("w1")
    by_version = sum(n for (_, _, adds, _) in lg for (_, n) in adds)
    rows = len(column("w1"))
    print(f"WITNESS D1-W1 (e2e): A told {r}; log has {len(lg)} versions; snapshot {rows} rows; "
          f"rows delivered to a by-version reader {by_version} (committed 20)")
    return r[0] == "ok" and len(lg) == 3 and by_version == 30


def w2():
    """Append vs OPTIMIZE in the retry window: rows duplicated."""
    write_deltalake(uri("w2"), ids(0, 10), storage_options=opts(SERVER))
    write_deltalake(uri("w2"), ids(10, 20), mode="append", storage_options=opts(SERVER))
    ctl(f"/__ctl/arm?key={commit_key('w2', 2)}&mode=after-hold")
    p, q = start_a("append", "w2")
    wait_for("landed")
    m = table("w2").optimize.compact()
    print(f"  OPTIMIZE (writer B): {m.get('numFilesRemoved')} files removed, {m.get('numFilesAdded')} added")
    ctl("/__ctl/release")
    r = finish_a(p, q)
    log("w2")
    col = column("w2")
    dup = sorted({i for i in col if col.count(i) > 1})
    print(f"WITNESS D1-W2 (e2e): A told {r}; table has {len(col)} rows (30 written); duplicated ids {dup}")
    return len(col) == 40 and dup == list(range(100, 110))


def w3():
    """Append vs DELETE in the retry window: deleted rows return."""
    write_deltalake(uri("w3"), ids(0, 10), storage_options=opts(SERVER))
    ctl(f"/__ctl/arm?key={commit_key('w3', 1)}&mode=after-hold")
    p, q = start_a("append", "w3")
    wait_for("landed")
    m = table("w3").delete("id >= 105")
    print(f"  DELETE id >= 105 (writer B): {m.get('num_deleted_rows')} rows deleted")
    ctl("/__ctl/release")
    r = finish_a(p, q)
    log("w3")
    col = column("w3")
    back = sorted(i for i in col if i >= 105)
    print(f"WITNESS D1-W3 (e2e): A told {r}; table has {len(col)} rows (expected 15); "
          f"rows the DELETE removed that are present: {back}")
    return len(back) > 0


def w4():
    """A DELETE whose PUT is applied but answered 503."""
    write_deltalake(uri("w4"), ids(0, 10), storage_options=opts(SERVER))
    ctl(f"/__ctl/arm?key={commit_key('w4', 1)}&mode=after")
    r = finish_a(*start_a("delete-all", "w4"))
    lg = log("w4")
    rows = len(column("w4"))
    print(f"WITNESS D1-W4 (e2e): A told {r}; v1 is {lg[1][1]}; table has {rows} rows")
    return r[0] == "err" and rows == 0


def create_race(name, mode_a, b):
    ctl(f"/__ctl/arm?key={commit_key(name, 0)}&mode=before")
    p, q = start_a(f"create-{mode_a}", name)
    wait_for("held")
    b()
    ctl("/__ctl/release")
    return finish_a(p, q)


def describe(dt):
    md = dt.metadata()
    return md.id, [f.name for f in dt.schema().fields], md.configuration.get("delta.appendOnly")


def w5():
    """Two 'create if not exists' (mode='ignore'); B wins and writes data."""
    before = {}

    def b():
        DeltaTable.create(uri("w5"), schema=pa.schema([("name", pa.string()), ("value", pa.int64())]),
                          mode="ignore", configuration={"delta.appendOnly": "true"}, storage_options=opts(SERVER))
        write_deltalake(uri("w5"), pa.table({"name": ["a", "b", "c"], "value": pa.array([1, 2, 3], pa.int64())}),
                        mode="append", storage_options=opts(SERVER))
        before["d"] = describe(table("w5"))

    r = create_race("w5", "ignore", b)
    log("w5")
    after = describe(table("w5"))
    data = table("w5").to_pyarrow_table().to_pylist()
    print(f"WITNESS D2-W5 (e2e): A told {r}; table was {before['d']}, is now {after}; rows read back {data}")
    return r[0] == "ok" and after[0] != before["d"][0] and after[2] is None


def w6():
    """Two creates with mode='error'."""
    def b():
        DeltaTable.create(uri("w6"), schema=pa.schema([("name", pa.string())]), mode="error",
                          storage_options=opts(SERVER))

    r = create_race("w6", "error", b)
    lg = log("w6")
    print(f"WITNESS D2-W6 (e2e): mode='error' told {r}; the log has {len(lg)} CREATE TABLE versions")
    return r[0] == "ok" and len(lg) == 2


def optimize_race(name, kind):
    """A's commit PUT of v2 is held (no fault) while B's OPTIMIZE compacts the table into one file at v2."""
    write_deltalake(uri(name), ids(0, 10), storage_options=opts(SERVER))
    write_deltalake(uri(name), ids(10, 20), mode="append", storage_options=opts(SERVER))
    ctl(f"/__ctl/arm?key={commit_key(name, 2)}&mode=before")
    p, q = start_a(kind, name)
    wait_for("held")
    m = table(name).optimize.compact()
    print(f"  OPTIMIZE (writer B): {m.get('numFilesRemoved')} files removed, {m.get('numFilesAdded')} added")
    ctl("/__ctl/release")
    r = finish_a(p, q)
    log(name)
    return r, sorted(column(name))


def w7():
    """Full overwrite vs OPTIMIZE (D3): no fault, only the order of two commits."""
    r, col = optimize_race("w7", "overwrite")
    old = [i for i in col if i < 100]
    print(f"WITNESS D3-W7 (e2e): overwrite told {r}; table has {len(col)} rows (expected the 10 new ones); "
          f"old rows still present: {len(old)}")
    return r[0] == "ok" and len(old) > 0


def w8():
    """DELETE without a predicate vs OPTIMIZE (D3)."""
    r, col = optimize_race("w8", "delete-no-predicate")
    print(f"WITNESS D3-W8 (e2e): delete() told {r}; table has {len(col)} rows (expected 0)")
    return r[0] == "ok" and len(col) > 0


SCENARIOS = {"w1": w1, "w2": w2, "w3": w3, "w4": w4, "w5": w5, "w6": w6, "w7": w7, "w8": w8}

if __name__ == "__main__":
    print(f"deltalake {deltalake.__version__}, pyarrow {pa.__version__}")
    s3().create_bucket(Bucket=BUCKET)
    results = {}
    for name in sys.argv[3:] or SCENARIOS:
        print(f"--- {name}: {SCENARIOS[name].__doc__}")
        results[name] = SCENARIOS[name]()
    print("SUMMARY " + " ".join(f"{k}={'witnessed' if v else 'NOT-witnessed'}" for k, v in results.items()))
    sys.stdout.flush()
    sys.stderr.flush()
    # os._exit: the package's runtime threads abort the interpreter's normal teardown ("terminate called
    # without an active exception") after all output; skip the teardown so the exit code survives.
    os._exit(0 if all(results.values()) else 1)
