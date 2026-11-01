// P-4 probe: a pessimistic transaction's one-phase commit writes its record at the commit timestamp c without looking at
// the key's records there. If another transaction U rolled back on that key with start_ts = c, U's rollback record (which
// TiKV writes "in case that a stale prewrite command is received after a cleanup command") is replaced.
// Usage: p4 <pd-addr> <mode>   mode: overwrite | control
//
// T locks k pessimistically at F = S. U (start u) tries to prewrite k (refused: T's lock) and its client rolls k back:
// a rollback record of U at (k, u). A read at u-1 (overwrite) or u+5 (control) pushes TiKV's max_ts; T's one-phase
// prewrite of k then commits at max_ts + 1: u (overwrite) or u + 6 (control). Then a late prewrite of U at k arrives.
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
	if mode != "overwrite" && mode != "control" {
		fmt.Println("mode: overwrite | control")
		os.Exit(2)
	}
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
	mvcc := func(k []byte, tag string) {
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k})).Resp.(*kvrpcpb.MvccGetByKeyResponse)
		fmt.Printf("%s mvcc: error=%q\n  lock=%v\n  writes=%v\n", tag, r.Error, r.Info.GetLock(), r.Info.GetWrites())
	}

	prefix := fmt.Sprintf("p4-%d-", time.Now().UnixNano())
	k := []byte(prefix + "k")
	ko := []byte(prefix + "other") // another key of the region, for the read that pushes max_ts

	// 1. T locks k pessimistically at F = S (its primary)
	sT := ts()
	fT := sT
	lk := &kvrpcpb.PessimisticLockRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: k}},
		PrimaryLock:  k,
		StartVersion: sT,
		ForUpdateTs:  fT,
		LockTtl:      20000,
		WaitTimeout:  -1,
		MinCommitTs:  fT + 1,
	}
	r1 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, lk)).Resp.(*kvrpcpb.PessimisticLockResponse)
	fmt.Printf("key %q  T.start_ts=%d F=%d\n1 T acquire k: errors=%v region_error=%v\n", k, sT, fT, r1.Errors, r1.RegionError)

	// 2. U (optimistic) begins at u, tries to prewrite k: refused by T's lock; U's client rolls k back
	u := ts()
	pwU := &kvrpcpb.PrewriteRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("vU")}},
		PrimaryLock:  k,
		StartVersion: u,
		LockTtl:      3000,
		MinCommitTs:  u + 1,
		TxnSize:      1,
	}
	r2 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwU)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("2 U.start_ts=%d prewrite k: errors=%v region_error=%v\n", u, r2.Errors, r2.RegionError)
	r2b := send(k, tikvrpc.NewRequest(tikvrpc.CmdBatchRollback, &kvrpcpb.BatchRollbackRequest{StartVersion: u, Keys: [][]byte{k}})).Resp.(*kvrpcpb.BatchRollbackResponse)
	fmt.Printf("2 U rollback k: error=%v region_error=%v\n", r2b.Error, r2b.RegionError)
	mvcc(k, "2")

	// 3. a read pushes TiKV's max_ts: to u-1 (overwrite: T's one-phase commit lands at u) or u+5 (control: at u+6)
	at := u - 1
	if mode == "control" {
		at = u + 5
	}
	r3 := send(ko, tikvrpc.NewRequest(tikvrpc.CmdGet, &kvrpcpb.GetRequest{Key: ko, Version: at})).Resp.(*kvrpcpb.GetResponse)
	fmt.Printf("3 read %q at %d: not_found=%v error=%v\n", ko, at, r3.NotFound, r3.Error)

	// 4. T's one-phase prewrite of k (DoPessimisticCheck, as client-go sends it: minimum F+1, max_commit_ts well above)
	pwT := &kvrpcpb.PrewriteRequest{
		Mutations:          []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("vT")}},
		PrimaryLock:        k,
		StartVersion:       sT,
		LockTtl:            3000,
		ForUpdateTs:        fT,
		PessimisticActions: []kvrpcpb.PrewriteRequest_PessimisticAction{kvrpcpb.PrewriteRequest_DO_PESSIMISTIC_CHECK},
		MinCommitTs:        fT + 1,
		MaxCommitTs:        ts() + (10000 << 18),
		TxnSize:            1,
		TryOnePc:           true,
	}
	r4 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwT)).Resp.(*kvrpcpb.PrewriteResponse)
	c := r4.OnePcCommitTs
	fmt.Printf("4 T one-phase prewrite k: errors=%v region_error=%v one_pc_commit_ts=%d\n", r4.Errors, r4.RegionError, c)
	fmt.Printf("   T's commit timestamp %d vs U's start %d: %s\n", c, u, map[bool]string{true: "EQUAL (the rollback record's position)", false: "different"}[c == u])
	mvcc(k, "4")

	// 5. a late prewrite of U at k (a delayed or retried request): the rollback record is what refuses it
	r5 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwU)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("5 U late prewrite k: errors=%v region_error=%v\n", r5.Errors, r5.RegionError)
	mvcc(k, "5")

	// 6. U's status as a resolver reads it (CheckTxnStatus at U's primary k, rolling back if not found)
	cts := ts()
	r6 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCheckTxnStatus, &kvrpcpb.CheckTxnStatusRequest{PrimaryKey: k, LockTs: u,
		CallerStartTs: cts, CurrentTs: cts, RollbackIfNotExist: true})).Resp.(*kvrpcpb.CheckTxnStatusResponse)
	fmt.Printf("6 CheckTxnStatus(U at k): error=%v action=%v lock_ttl=%d commit_version=%d lock_info=%v\n",
		r6.Error, r6.Action, r6.LockTtl, r6.CommitVersion, r6.LockInfo)

	// 7. a commit of U (the experiment's client plays it): TiKV refuses a rolled-back transaction's commit
	cU := ts()
	r7 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{StartVersion: u, Keys: [][]byte{k}, CommitVersion: cU})).Resp.(*kvrpcpb.CommitResponse)
	fmt.Printf("7 U commit k at %d: error=%v region_error=%v\n", cU, r7.Error, r7.RegionError)
	mvcc(k, "7")
}
