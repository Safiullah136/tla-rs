// SL-1 probe: shared-lock waiters woken together are re-locked by one AcquirePessimisticLockResumed, each as an
// exclusive lock on the same snapshot: does the later item overwrite the earlier one, both told they hold the key?
// Usage: sl1 <pd-addr> <mode>   mode: shared | exclusive | shared-normal
//
//   shared        — two transactions A, B request a SHARED pessimistic lock on k in force-lock (fair locking) wake-up
//                   mode while H holds an exclusive lock on k; H releases. The wait queue pops consecutive shared-lock
//                   waiters together (`pop_for_waking_up`), the scheduler resumes both in one command, and the resumed
//                   command acquires every item as an exclusive lock (`is_shared_lock_req = false`).
//   exclusive     — the control: A and B request EXCLUSIVE locks in force-lock mode: one waiter is woken per release.
//   shared-normal — the control: shared requests in the normal (legacy) wake-up mode: a woken legacy waiter is answered
//                   with a write conflict and retries, nothing is re-locked on its behalf.
package main

import (
	"context"
	"fmt"
	"os"
	"sync"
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
	send := func(key []byte, req *tikvrpc.Request, timeout time.Duration) (*tikvrpc.Response, error) {
		bo := tikv.NewBackofferWithVars(ctx, 20000, nil)
		loc, err := store.GetRegionCache().LocateKey(bo, key)
		must(err)
		return store.SendReq(bo, req, loc.Region, timeout)
	}
	k := []byte(fmt.Sprintf("sl1-%d-k", time.Now().UnixNano()))

	op := kvrpcpb.Op_SharedPessimisticLock
	wake := kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeForceLock
	switch mode {
	case "shared":
	case "exclusive":
		op = kvrpcpb.Op_PessimisticLock
	case "shared-normal":
		wake = kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeNormal
	default:
		fmt.Println("mode: shared | exclusive | shared-normal")
		os.Exit(2)
	}

	lockReq := func(start, fut uint64, op kvrpcpb.Op, wake kvrpcpb.PessimisticLockWakeUpMode, waitMs int64) *tikvrpc.Request {
		req := &kvrpcpb.PessimisticLockRequest{
			Mutations:    []*kvrpcpb.Mutation{{Op: op, Key: k}},
			PrimaryLock:  k, StartVersion: start, ForUpdateTs: fut, LockTtl: 20000, WaitTimeout: waitMs,
			MinCommitTs: fut + 1, WakeUpMode: wake,
		}
		return tikvrpc.NewRequest(tikvrpc.CmdPessimisticLock, req)
	}
	show := func(tag string) {
		r, err := send(k, tikvrpc.NewRequest(tikvrpc.CmdMvccGetByKey, &kvrpcpb.MvccGetByKeyRequest{Key: k}), 10*time.Second)
		must(err)
		mv := r.Resp.(*kvrpcpb.MvccGetByKeyResponse)
		l := mv.Info.GetLock()
		if l == nil {
			fmt.Printf("%s: k has no lock (error=%q)\n", tag, mv.Error)
		} else {
			fmt.Printf("%s: k lock type=%v start_ts=%d for_update_ts=%d\n", tag, l.Type, l.StartTs, l.ForUpdateTs)
		}
	}
	report := func(name string, start uint64, r *tikvrpc.Response, err error) {
		if err != nil {
			fmt.Printf("%s (start %d): RPC error %v\n", name, start, err)
			return
		}
		p := r.Resp.(*kvrpcpb.PessimisticLockResponse)
		fmt.Printf("%s (start %d): region_error=%v errors=%v results=%v\n", name, start, p.RegionError, p.Errors, p.Results)
	}

	// H holds an exclusive pessimistic lock on k
	h := ts()
	rh, err := send(k, lockReq(h, h, kvrpcpb.Op_PessimisticLock, kvrpcpb.PessimisticLockWakeUpMode_WakeUpModeNormal, 0), 10*time.Second)
	report("H exclusive lock", h, rh, err)
	show("after H's lock")

	// A then B wait on k (each started before H releases; for_update_ts at their start)
	a, b := ts(), ts()
	var wg sync.WaitGroup
	var ra, rb *tikvrpc.Response
	var ea, eb error
	var ta, tb time.Time
	t0 := time.Now()
	wg.Add(2)
	// (TiKV caps a request's wait at `pessimistic-txn.wait-for-lock-timeout`, 1 s by default: the release comes well
	// within it, so no waiter is answered by its timeout)
	go func() { defer wg.Done(); ra, ea = send(k, lockReq(a, a, op, wake, 10000), 30*time.Second); ta = time.Now() }()
	time.Sleep(200 * time.Millisecond)
	go func() { defer wg.Done(); rb, eb = send(k, lockReq(b, b, op, wake, 10000), 30*time.Second); tb = time.Now() }()
	time.Sleep(200 * time.Millisecond)
	fmt.Printf("A (start %d) and B (start %d) sent at +0ms and +200ms: op=%v wake_up_mode=%v\n", a, b, op, wake)

	// H releases its lock: the wait queue wakes waiters
	tr := time.Now()
	rr, err := send(k, tikvrpc.NewRequest(tikvrpc.CmdPessimisticRollback,
		&kvrpcpb.PessimisticRollbackRequest{StartVersion: h, ForUpdateTs: h, Keys: [][]byte{k}}), 10*time.Second)
	must(err)
	fmt.Printf("H's release sent at +%dms\n", tr.Sub(t0).Milliseconds())
	fmt.Printf("H releases (pessimistic rollback): errors=%v\n", rr.Resp.(*kvrpcpb.PessimisticRollbackResponse).Errors)
	wg.Wait()
	fmt.Printf("A answered at +%dms (%s the release); B answered at +%dms (%s the release)\n",
		ta.Sub(t0).Milliseconds(), when(ta, tr), tb.Sub(t0).Milliseconds(), when(tb, tr))
	report("A", a, ra, ea)
	report("B", b, rb, eb)
	show("after the wake-up")
	// does A hold the lock it was told it holds? its pessimistic prewrite of k checks it (`DoPessimisticCheck`)
	pw := &kvrpcpb.PrewriteRequest{
		Mutations:    []*kvrpcpb.Mutation{{Op: kvrpcpb.Op_Put, Key: k, Value: []byte("from-A")}},
		PrimaryLock:  k, StartVersion: a, LockTtl: 20000, ForUpdateTs: a,
		PessimisticActions: []kvrpcpb.PrewriteRequest_PessimisticAction{kvrpcpb.PrewriteRequest_DO_PESSIMISTIC_CHECK},
		MinCommitTs: a + 1,
	}
	rp, err := send(k, tikvrpc.NewRequest(tikvrpc.CmdPrewrite, pw), 10*time.Second)
	must(err)
	fmt.Printf("A's pessimistic prewrite of k: region_error=%v errors=%v\n", rp.Resp.(*kvrpcpb.PrewriteResponse).RegionError, rp.Resp.(*kvrpcpb.PrewriteResponse).Errors)
	show("after A's prewrite")
}

func when(t, release time.Time) string {
	if t.Before(release) {
		return "before"
	}
	return "after"
}
