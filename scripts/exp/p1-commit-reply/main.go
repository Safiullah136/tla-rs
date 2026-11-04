// P-1, the commit-reply variant: a pessimistic transaction T whose rollback record at its primary was collapsed takes a
// pessimistic lock there again (a late acquire), and T's commit request then removes that lock, commits nothing and
// replies success; a resolver afterwards finds T rolled back.
// Usage: p1c <pd-addr> <mode>   mode: collapse | control
//
// collapse: T's unprotected rollback at (k, S) (BatchRollback with no lock on k) is collapsed by another transaction's
// rollback at (k, U); control: the same without U's rollback, so T's rollback record stays.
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
	if mode != "collapse" && mode != "control" {
		fmt.Println("mode: collapse | control")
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
	rollback := func(k []byte, start uint64) *kvrpcpb.BatchRollbackResponse {
		return send(k, tikvrpc.NewRequest(tikvrpc.CmdBatchRollback, &kvrpcpb.BatchRollbackRequest{StartVersion: start, Keys: [][]byte{k}})).Resp.(*kvrpcpb.BatchRollbackResponse)
	}

	k := []byte(fmt.Sprintf("p1c-%d", time.Now().UnixNano()))
	s := ts() // T's start
	u := ts() // U's start (another transaction, above S)
	fmt.Printf("key %q  T.start_ts=%d  U.start_ts=%d  mode=%s\n", k, s, u, mode)

	// 1. T is rolled back on k while it holds no lock there (the client gives up; a resolver's BatchRollback): the
	//    missing-lock path writes T's rollback record at (k, S), unprotected
	r1 := rollback(k, s)
	fmt.Printf("1 BatchRollback(T, k): error=%v region_error=%v\n", r1.Error, r1.RegionError)
	mvcc(k, "1")

	// 2. (collapse) U is rolled back on k the same way: U's record at (k, U), and T's earlier unprotected one collapsed
	if mode == "collapse" {
		r2 := rollback(k, u)
		fmt.Printf("2 BatchRollback(U, k): error=%v region_error=%v\n", r2.Error, r2.RegionError)
		mvcc(k, "2")
	}

	// 3. T's late pessimistic lock request on k, as a retried acquire carries it (a fresh for_update_ts F above U)
	f := ts()
	lk := &kvrpcpb.PessimisticLockRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: k}},
		PrimaryLock:  k,
		StartVersion: s,
		ForUpdateTs:  f,
		LockTtl:      3000,
		WaitTimeout:  -1,
		MinCommitTs:  f + 1,
	}
	r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, lk)).Resp.(*kvrpcpb.PessimisticLockResponse)
	fmt.Printf("3 PessimisticLock(T, k, for_update_ts %d): errors=%v region_error=%v\n", f, r3.Errors, r3.RegionError)
	mvcc(k, "3")

	// 4. T's commit request on k (its primary) at C
	c := ts()
	r4 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{StartVersion: s, Keys: [][]byte{k}, CommitVersion: c})).Resp.(*kvrpcpb.CommitResponse)
	fmt.Printf("4 Commit(T, k, %d): error=%v region_error=%v commit_version=%d\n", c, r4.Error, r4.RegionError, r4.CommitVersion)
	mvcc(k, "4")

	// 5. what a resolver learns of T at its primary
	cts := ts()
	r5 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCheckTxnStatus, &kvrpcpb.CheckTxnStatusRequest{PrimaryKey: k, LockTs: s,
		CallerStartTs: cts, CurrentTs: cts, RollbackIfNotExist: true})).Resp.(*kvrpcpb.CheckTxnStatusResponse)
	fmt.Printf("5 CheckTxnStatus(T at k): error=%v action=%v lock_ttl=%d commit_version=%d\n", r5.Error, r5.Action, r5.LockTtl, r5.CommitVersion)
	mvcc(k, "5")

	// 6. a read of k after T's commit timestamp: T's value would be there had T committed
	r6 := send(k, tikvrpc.NewRequest(tikvrpc.CmdGet, &kvrpcpb.GetRequest{Key: k, Version: ts()})).Resp.(*kvrpcpb.GetResponse)
	fmt.Printf("6 Get(k): not_found=%v value=%q error=%v\n", r6.NotFound, r6.Value, r6.Error)
}
