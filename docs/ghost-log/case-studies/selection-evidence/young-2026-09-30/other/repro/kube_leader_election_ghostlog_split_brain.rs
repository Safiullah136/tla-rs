//! ghost-log survey reproduction (scratch clone only). A fake API server keeps one Lease in memory
//! and applies JSON merge patches the way the API server does for a patch without
//! `metadata.resourceVersion` (no precondition). Two candidates both GET the expired lease before
//! either PATCHes; both patches succeed and both calls return `Acquired`.
use std::sync::{Arc, Mutex};
use std::time::Duration;

use bytes::Bytes;
use http::{Request, Response, StatusCode};
use http_body_util::BodyExt;
use kube::client::Body;
use kube_leader_election::{LeaseLock, LeaseLockParams, LeaseLockResult};
use serde_json::{json, Value};
use tokio::sync::Barrier;

fn merge(target: &mut Value, patch: &Value) {
    if let (Some(t), Some(p)) = (target.as_object_mut(), patch.as_object()) {
        for (k, v) in p {
            if v.is_object() && t.get(k).map_or(false, |x| x.is_object()) {
                merge(t.get_mut(k).unwrap(), v);
            } else {
                t.insert(k.clone(), v.clone());
            }
        }
    }
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn two_candidates_both_acquire_an_expired_lease() {
    let lease = Arc::new(Mutex::new(json!({
        "apiVersion": "coordination.k8s.io/v1", "kind": "Lease",
        "metadata": {"name": "l", "namespace": "default", "resourceVersion": "1"},
        "spec": {"holderIdentity": "old", "leaseDurationSeconds": 1,
                 "acquireTime": "2020-01-01T00:00:00.000000Z", "renewTime": "2020-01-01T00:00:00.000000Z",
                 "leaseTransitions": 0}
    })));
    let gets_done = Arc::new(Barrier::new(2)); // both GETs are answered before any PATCH lands
    let patches = Arc::new(Mutex::new(Vec::<Value>::new()));

    let svc = {
        let (lease, gets_done, patches) = (lease.clone(), gets_done.clone(), patches.clone());
        tower::service_fn(move |req: Request<Body>| {
            let (lease, gets_done, patches) = (lease.clone(), gets_done.clone(), patches.clone());
            async move {
                let method = req.method().clone();
                let body = req.into_body().collect().await.unwrap().to_bytes();
                let out = if method == http::Method::GET {
                    let snapshot = lease.lock().unwrap().clone();
                    gets_done.wait().await;
                    snapshot
                } else {
                    let p: Value = serde_json::from_slice(&body).unwrap();
                    patches.lock().unwrap().push(p.clone());
                    let mut l = lease.lock().unwrap();
                    merge(&mut l, &p);
                    let rv: u64 = l["metadata"]["resourceVersion"].as_str().unwrap().parse().unwrap();
                    l["metadata"]["resourceVersion"] = json!((rv + 1).to_string());
                    l.clone()
                };
                Ok::<_, std::convert::Infallible>(
                    Response::builder().status(StatusCode::OK)
                        .header("content-type", "application/json")
                        .body(Body::from(Bytes::from(serde_json::to_vec(&out).unwrap()))).unwrap(),
                )
            }
        })
    };
    let client = kube::Client::new(svc, "default");
    let mk = |id: &str| LeaseLock::new(client.clone(), "default", LeaseLockParams {
        lease_name: "l".into(), holder_id: id.into(), lease_ttl: Duration::from_secs(15) });
    let (a, b) = (mk("a"), mk("b"));
    let (ra, rb) = tokio::join!(a.try_acquire_or_renew(), b.try_acquire_or_renew());
    let (ra, rb) = (ra.unwrap(), rb.unwrap());
    let holder = |r: &LeaseLockResult| r.lease().unwrap().spec.as_ref().unwrap().holder_identity.clone();
    println!("a: acquired={} holder={:?}", matches!(ra, LeaseLockResult::Acquired(_)), holder(&ra));
    println!("b: acquired={} holder={:?}", matches!(rb, LeaseLockResult::Acquired(_)), holder(&rb));
    for p in patches.lock().unwrap().iter() {
        println!("patch sent: {p}");
        assert!(p["metadata"].get("resourceVersion").is_none(), "patch carries no precondition");
    }
    assert!(matches!(ra, LeaseLockResult::Acquired(_)) && matches!(rb, LeaseLockResult::Acquired(_)),
        "BUG: both candidates were told they acquired the lease");
}
