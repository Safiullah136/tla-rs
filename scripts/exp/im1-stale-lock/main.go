// IM-1 probe: a re-lock that falls back to Raft leaves the older in-memory pessimistic lock in front of the new one.
// Usage: im1 <pd-addr> <mode>   mode: inspect | rollback | heartbeat | control (the rollback with a re-lock that fits the table)
//
// Needs TiKV with in-memory pessimistic locks on (the default) and a small per-peer table (tikv.toml here:
// in-memory-peer-size-limit = "1KB"). Transaction T locks k at F1 (into the table), then re-locks k at F2 > F1 together
// with enough new keys that the batch does not fit the table: the whole batch goes through Raft, k's new lock L2 lands in
// CF_LOCK as `Modify::PessimisticLock`, which the scheduler's deletion marking skips, so the table keeps L1.
package main

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"time"

	"github.com/pingcap/kvproto/pkg/kvrpcpb"
	"github.com/tikv/client-go/v2/oracle"
	"github.com/tikv/client-go/v2/tikv"
	"github.com/tikv/client-go/v2/tikvrpc"
	"github.com/tikv/client-go/v2/txnkv"
)

func must(err error) {
	if err != nil {
		fmt.Println("FATAL:", err)
		os.Exit(1)
	}
}

func main() {
	pd, mode := os.Args[1], os.Args[2]
	client, err := txnkv.NewClient([]string{pd})
	must(err)
	store := client.KVStore
	ctx := context.Background()
	ts := func() uint64 {
		t, err := store.GetOracle().GetTimestamp(ctx, &oracle.Option{TxnScope: oracle.GlobalTxnScope})
		must(err)
		return t
	}
	send := func(key []byte, req *tikvrpc.Request) *tikvrpc.Response {
		bo := tikv.NewBackofferWithVars(ctx, 20000, nil)
		loc, err := store.GetRegionCache().LocateKey(bo, key)
		must(err)
		resp, err := store.SendReq(bo, req, loc.Region, 10*time.Second)
		must(err)
		return resp
	}
	prefix := fmt.Sprintf("im1-%d-", time.Now().UnixNano())
	k := []byte(prefix + "k")
	s := ts()
	f1 := s
	fmt.Printf("key %q  T.start_ts=%d F1=%d\n", k, s, f1)

	lock := func(keys [][]byte, fut uint64) *kvrpcpb.PessimisticLockResponse {
		ms := make([]*kvrpcpb.Mutation, 0, len(keys))
		for _, kk := range keys {
			ms = append(ms, &kvrpcpb.Mutation{Op: kvrpcpb.Op_PessimisticLock, Key: kk})
		}
		req := &kvrpcpb.PessimisticLockRequest{Mutations: ms, PrimaryLock: k, StartVersion: s, ForUpdateTs: fut,
			LockTtl: 20000, WaitTimeout: -1, MinCommitTs: fut + 1}
		return send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, req)).Resp.(*kvrpcpb.PessimisticLockResponse)
	}
	// the two views of k's lock: the table first (MvccGetByKey / load_lock-style) and storage first (ScanLock: storage wins)
	views := func(tag string) {
		mv := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k})).Resp.(*kvrpcpb.MvccGetByKeyResponse)
		fmt.Printf("%s MvccGetByKey: error=%q lock=%v\n", tag, mv.Error, mv.Info.GetLock())
		sl := send(k, tikvrpc.NewRequest(tikvrpc.CmdScanLock, &kvrpcpb.ScanLockRequest{MaxVersion: ts(), StartKey: k, EndKey: append(append([]byte{}, k...), 0), Limit: 10})).Resp.(*kvrpcpb.ScanLockResponse)
		for _, l := range sl.Locks {
			if bytes.Equal(l.Key, k) {
				fmt.Printf("%s ScanLock: k lock_version=%d for_update_ts=%d ttl=%d type=%v\n", tag, l.LockVersion, l.LockForUpdateTs, l.LockTtl, l.LockType)
			}
		}
		if len(sl.Locks) == 0 {
			fmt.Printf("%s ScanLock: no lock at k (error=%v)\n", tag, sl.Error)
		}
	}

	// 1. T locks k at F1: a one-key batch, into the in-memory table
	r1 := lock([][]byte{k}, f1)
	fmt.Printf("1 lock k @F1: errors=%v region_error=%v\n", r1.Errors, r1.RegionError)
	views("1")

	// 2. T re-locks k at F2 > F1 with 16 new 200-byte keys: the batch exceeds the 1 KB table, so it goes through Raft
	f2 := ts()
	keys := [][]byte{k}
	n := 16
	if mode == "control" { n = 0 } // the control: the re-lock of k alone fits the table (no fallback to Raft)
	for i := 0; i < n; i++ {
		keys = append(keys, []byte(fmt.Sprintf("%s%03d-%s", prefix, i, string(bytes.Repeat([]byte("x"), 200)))))
	}
	r2 := lock(keys, f2)
	fmt.Printf("2 re-lock k + %d keys @F2=%d: errors=%v region_error=%v\n", n, f2, r2.Errors, r2.RegionError)
	views("2")

	switch mode {
	case "inspect":
	case "rollback", "control":
		// 3. a pessimistic rollback of T at F1 < Fmid < F2: L2 (at F2) should stay (the rollback deletes a lock only at
		//    or below the request's for_update_ts)
		fmid := f1 + 1
		pr := &kvrpcpb.PessimisticRollbackRequest{StartVersion: s, ForUpdateTs: fmid, Keys: [][]byte{k}}
		r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticRollback, pr)).Resp.(*kvrpcpb.PessimisticRollbackResponse)
		fmt.Printf("3 pessimistic rollback k @Fmid=%d (F1 < Fmid < F2): errors=%v region_error=%v\n", fmid, r3.Errors, r3.RegionError)
		views("3")
	case "heartbeat":
		// 3. T's heartbeat on its primary k: it reads the lock and writes it back with the new TTL
		hb := &kvrpcpb.TxnHeartBeatRequest{PrimaryLock: k, StartVersion: s, AdviseLockTtl: 30000}
		r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdTxnHeartBeat, hb)).Resp.(*kvrpcpb.TxnHeartBeatResponse)
		fmt.Printf("3 heartbeat k: error=%v lock_ttl=%d region_error=%v\n", r3.Error, r3.LockTtl, r3.RegionError)
		views("3")
	default:
		fmt.Println("mode: inspect | rollback | heartbeat")
		os.Exit(2)
	}
}
