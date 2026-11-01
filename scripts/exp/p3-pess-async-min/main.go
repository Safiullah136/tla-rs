// P-3 probe: a pessimistic transaction's async-commit (or one-phase) prewrite over a key it locked with conflict.
// Usage: p3 <pd-addr> <mode>   mode: async | onepc
//
// Transaction B commits key k at C2; transaction A, whose for_update_ts F is below C2, locks k in force-lock mode
// (fair locking: TiKV grants the lock at C2, `LockedWithConflict`) and prewrites k with async commit (or 1PC) at its
// for_update_ts F, the lock's C2 as the expected for_update_ts (what client-go sends). The question: is A's commit
// timestamp above C2?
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
	mvcc := func(k []byte, tag string) {
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k})).Resp.(*kvrpcpb.MvccGetByKeyResponse)
		fmt.Printf("%s mvcc: error=%q\n  lock=%v\n  writes=%v\n", tag, r.Error, r.Info.GetLock(), r.Info.GetWrites())
	}
	get := func(k []byte, at uint64, tag string) {
		r := send(k, tikvrpc.NewRequest(tikvrpc.CmdGet, &kvrpcpb.GetRequest{Key: k, Version: at})).Resp.(*kvrpcpb.GetResponse)
		fmt.Printf("%s get at %d: value=%q not_found=%v error=%v\n", tag, at, r.Value, r.NotFound, r.Error)
	}

	k := []byte(fmt.Sprintf("p3-%d", time.Now().UnixNano()))
	// A begins: its start and its for_update_ts F (the statement's)
	sA := ts()
	fA := sA
	fmt.Printf("key %q  A.start_ts=%d A.for_update_ts=%d\n", k, sA, fA)

	// 1. B (optimistic, two-phase) writes k and commits at C2 > F
	sB := ts()
	pwB := &kvrpcpb.PrewriteRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("vB")}},
		PrimaryLock:  k,
		StartVersion: sB,
		LockTtl:      3000,
		MinCommitTs:  sB + 1,
		TxnSize:      1,
	}
	r1 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwB)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("1 B prewrite: errors=%v region_error=%v\n", r1.Errors, r1.RegionError)
	c2 := ts()
	r1c := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{StartVersion: sB, Keys: [][]byte{k}, CommitVersion: c2})).Resp.(*kvrpcpb.CommitResponse)
	fmt.Printf("1 B commit at C2=%d: error=%v region_error=%v\n", c2, r1c.Error, r1c.RegionError)

	// 2. A locks k at F in force-lock mode (fair locking), returning the value: LockedWithConflict at C2
	lk := &kvrpcpb.PessimisticLockRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_PessimisticLock, Key: k}},
		PrimaryLock:  k,
		StartVersion: sA,
		ForUpdateTs:  fA,
		LockTtl:      3000,
		WaitTimeout:  -1,
		MinCommitTs:  fA + 1,
		ReturnValues: true,
		WakeUpMode:   kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeForceLock,
	}
	r2 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, lk)).Resp.(*kvrpcpb.PessimisticLockResponse)
	fmt.Printf("2 A acquire (force-lock): errors=%v results=%v region_error=%v\n", r2.Errors, r2.Results, r2.RegionError)
	mvcc(k, "2")

	// 3. A prewrites k at its for_update_ts F with async commit (or 1PC), the lock's C2 expected (client-go's
	// ForUpdateTsConstraints for a key locked with conflict); max_commit_ts well above (client-go: current TS + window)
	pwA := &kvrpcpb.PrewriteRequest{
		Mutations:              []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("vA")}},
		PrimaryLock:            k,
		StartVersion:           sA,
		LockTtl:                3000,
		ForUpdateTs:            fA,
		PessimisticActions:     []kvrpcpb.PrewriteRequest_PessimisticAction{kvrpcpb.PrewriteRequest_DO_PESSIMISTIC_CHECK},
		MinCommitTs:            fA + 1,
		MaxCommitTs:            ts() + (10000 << 18),
		TxnSize:                1,
		ForUpdateTsConstraints: []*kvrpcpb.PrewriteRequest_ForUpdateTSConstraint{{Index: 0, ExpectedForUpdateTs: c2}},
	}
	switch mode {
	case "async":
		pwA.UseAsyncCommit = true
		pwA.Secondaries = [][]byte{}
	case "onepc":
		pwA.TryOnePc = true
	default:
		fmt.Println("mode: async | onepc")
		os.Exit(2)
	}
	r3 := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pwA)).Resp.(*kvrpcpb.PrewriteResponse)
	fmt.Printf("3 A prewrite (%s): errors=%v region_error=%v min_commit_ts=%d one_pc_commit_ts=%d\n",
		mode, r3.Errors, r3.RegionError, r3.MinCommitTs, r3.OnePcCommitTs)
	cA := r3.MinCommitTs
	if mode == "onepc" {
		cA = r3.OnePcCommitTs
	}
	fmt.Printf("   A's commit timestamp %d vs C2 %d: %s\n", cA, c2, map[bool]string{true: "ABOVE C2", false: "AT OR BELOW C2"}[cA > c2])

	// 4. async: A commits at its minimum (the client's decision: the maximum over its one key)
	if mode == "async" && cA != 0 {
		r4 := send(k, tikvrpc.NewRequest(tikvrpc.CmdCommit, &kvrpcpb.CommitRequest{StartVersion: sA, Keys: [][]byte{k}, CommitVersion: cA})).Resp.(*kvrpcpb.CommitResponse)
		fmt.Printf("4 A commit at %d: error=%v region_error=%v\n", cA, r4.Error, r4.RegionError)
	}
	mvcc(k, "5")
	// 6. the key's latest value: A read B's value through its lock and committed after it, so A's should win
	get(k, ts(), "6")
}
