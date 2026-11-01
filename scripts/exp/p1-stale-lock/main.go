// P-1 probe: a pessimistic lock request of transaction T that reaches TiKV after T committed the key.
// Usage: p1 <pd-addr> <mode>   mode: inspect | check | rollback | cleanup
package main

import (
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
	k := []byte(fmt.Sprintf("p1-%d", time.Now().UnixNano()))
	t1 := ts()
	fmt.Printf("key %q  T.start_ts=%d\n", k, t1)

	lock := func(fut uint64, mode kvrpcpb.PessimisticLockWakeUpMode) *kvrpcpb.PessimisticLockResponse {
		req := &kvrpcpb.PessimisticLockRequest{
			Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: k}},
			PrimaryLock:  k,
			StartVersion: t1,
			ForUpdateTs:  fut,
			LockTtl:      3000,
			WaitTimeout:  -1,
			MinCommitTs:  fut + 1,
			WakeUpMode:   mode,
		}
		return send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, req)).Resp.(*kvrpcpb.PessimisticLockResponse)
	}
	// 1. T locks k (normal mode), 2. prewrites it pessimistically, 3. commits it.
	r1 := lock(t1, kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeNormal)
	fmt.Printf("1 acquire: errors=%v region_error=%v\n", r1.Errors, r1.RegionError)
	pw := &kvrpcpb.PrewriteRequest{
		Mutations:          []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("v1")}},
		PrimaryLock:        k,
		StartVersion:       t1,
		LockTtl:            3000,
		ForUpdateTs:        t1,
		PessimisticActions: []kvrpcpb.PrewriteRequest_PessimisticAction{kvrpcpb.PrewriteRequest_DO_PESSIMISTIC_CHECK},
		MinCommitTs:        t1 + 1,
		TxnSize:            1,
	}
	r2 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pw)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("2 prewrite: errors=%v region_error=%v\n", r2.Errors, r2.RegionError)
	t2 := ts()
	cm := &kvrpcpb.CommitRequest{StartVersion: t1, Keys: [][]byte{k}, CommitVersion: t2}
	r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, cm)).Resp.(*kvrpcpb.CommitResponse)
	fmt.Printf("3 commit at %d: error=%v region_error=%v\n", t2, r3.Error, r3.RegionError)

	// 4. T's lock request, late: the same for_update_ts as step 1, force-lock mode (allow_lock_with_conflict).
	r4 := lock(t1, kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeForceLock)
	fmt.Printf("4 late acquire (force-lock): errors=%v results=%v region_error=%v\n", r4.Errors, r4.Results, r4.RegionError)

	mvcc := func(tag string) {
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k})).Resp.(*kvrpcpb.MvccGetByKeyResponse)
		fmt.Printf("%s mvcc: error=%q\n  lock=%v\n  writes=%v\n", tag, r.Error, r.Info.GetLock(), r.Info.GetWrites())
	}
	mvcc("5")

	switch mode {
	case "inspect":
	case "check": // what a resolver does on meeting the lock: check T's status through the lock's primary
		c := &kvrpcpb.CheckTxnStatusRequest{PrimaryKey: k, LockTs: t1, CallerStartTs: ts(), CurrentTs: ts(),
			RollbackIfNotExist: true, ResolvingPessimisticLock: true, VerifyIsPrimary: true}
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdCheckTxnStatus, c)).Resp.(*kvrpcpb.CheckTxnStatusResponse)
		fmt.Printf("6 check_txn_status: error=%v action=%v commit_version=%d lock_ttl=%d\n", r.Error, r.Action, r.CommitVersion, r.LockTtl)
		mvcc("7")
	case "rollback": // a rollback of T on k (the client's BatchRollback)
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdBatchRollback, &kvrpcpb.BatchRollbackRequest{StartVersion: t1, Keys: [][]byte{k}})).Resp.(*kvrpcpb.BatchRollbackResponse)
		fmt.Printf("6 batch_rollback: error=%v region_error=%v\n", r.Error, r.RegionError)
	case "cleanup": // Cleanup with current_ts 0 (no TTL check)
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdCleanup, &kvrpcpb.CleanupRequest{Key: k, StartVersion: t1, CurrentTs: 0})).Resp.(*kvrpcpb.CleanupResponse)
		fmt.Printf("6 cleanup: error=%v commit_version=%d region_error=%v\n", r.Error, r.CommitVersion, r.RegionError)
	}
}
