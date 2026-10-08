// [K8-2] go-libp2p-kad-dht side of the interoperability run (scripts/bench/libp2p-kad/interop/run.sh).
// Starts N DHT servers on localhost under the protocol /interop/kad/1.0.0 (namespace "v" accepts any value),
// stores a record and a provider record, writes their addresses to DIR/go-addrs, waits for DIR/rust-done, then reads
// what the Rust node stored: its record and its provider record, and looks the Rust node up.
package main

import (
	"context"
	"crypto/sha256"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/ipfs/go-cid"
	"github.com/libp2p/go-libp2p"
	dht "github.com/libp2p/go-libp2p-kad-dht"
	"github.com/libp2p/go-libp2p/core/host"
	"github.com/libp2p/go-libp2p/core/peer"
	mh "github.com/multiformats/go-multihash"
)

type anyValidator struct{}

func (anyValidator) Validate(string, []byte) error        { return nil }
func (anyValidator) Select(string, [][]byte) (int, error) { return 0, nil }

func contentCid(s string) cid.Cid {
	sum := sha256.Sum256([]byte(s))
	m, _ := mh.Encode(sum[:], mh.SHA2_256)
	return cid.NewCidV1(cid.Raw, m)
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func main() {
	n := flag.Int("n", 3, "number of Go DHT servers")
	dir := flag.String("dir", ".", "exchange directory")
	wait := flag.Duration("wait", 180*time.Second, "how long to wait for the Rust node")
	flag.Parse()
	ctx := context.Background()

	hosts := make([]host.Host, *n)
	dhts := make([]*dht.IpfsDHT, *n)
	for i := 0; i < *n; i++ {
		h, err := libp2p.New(libp2p.ListenAddrStrings("/ip4/127.0.0.1/tcp/0"))
		must(err)
		d, err := dht.New(h, dht.Mode(dht.ModeServer), dht.ProtocolPrefix("/interop"),
			dht.NamespacedValidator("v", anyValidator{}))
		must(err)
		hosts[i], dhts[i] = h, d
	}
	for i := 1; i < *n; i++ {
		must(hosts[i].Connect(ctx, peer.AddrInfo{ID: hosts[0].ID(), Addrs: hosts[0].Addrs()}))
	}
	for _, d := range dhts {
		<-d.RefreshRoutingTable()
	}
	tctx, cancel := context.WithTimeout(ctx, 30*time.Second)
	err := dhts[0].PutValue(tctx, "/v/go-key", []byte("go-value"))
	cancel()
	fmt.Printf("GO put go-key err=%v\n", err)
	tctx, cancel = context.WithTimeout(ctx, 30*time.Second)
	err = dhts[0].Provide(tctx, contentCid("go-content"), true)
	cancel()
	fmt.Printf("GO provide go-content err=%v\n", err)

	var lines []string
	for _, h := range hosts {
		for _, a := range h.Addrs() {
			lines = append(lines, fmt.Sprintf("%s/p2p/%s", a, h.ID()))
		}
	}
	must(os.WriteFile(filepath.Join(*dir, "go-addrs.tmp"), []byte(strings.Join(lines, "\n")+"\n"), 0o644))
	must(os.Rename(filepath.Join(*dir, "go-addrs.tmp"), filepath.Join(*dir, "go-addrs")))
	fmt.Println("GO ready")

	deadline := time.Now().Add(*wait)
	var rustID string
	for time.Now().Before(deadline) {
		if b, err := os.ReadFile(filepath.Join(*dir, "rust-done")); err == nil {
			rustID = strings.TrimSpace(string(b))
			break
		}
		time.Sleep(200 * time.Millisecond)
	}
	if rustID == "" {
		fmt.Println("GO rust node did not finish")
		os.Exit(1)
	}
	last := dhts[*n-1]
	tctx, cancel = context.WithTimeout(ctx, 30*time.Second)
	v, err := last.GetValue(tctx, "/v/rust-key", dht.Quorum(1))
	cancel()
	fmt.Printf("GO get rust-key value=%q err=%v\n", string(v), err)

	tctx, cancel = context.WithTimeout(ctx, 30*time.Second)
	found := false
	for p := range last.FindProvidersAsync(tctx, contentCid("rust-content"), 10) {
		if p.ID.String() == rustID {
			found = true
		}
	}
	cancel()
	fmt.Printf("GO find-providers rust-content rust_provider_found=%v\n", found)

	pid, err := peer.Decode(rustID)
	must(err)
	tctx, cancel = context.WithTimeout(ctx, 30*time.Second)
	info, err := last.FindPeer(tctx, pid)
	cancel()
	fmt.Printf("GO find-peer rust found=%v addrs=%d err=%v\n", err == nil && info.ID == pid, len(info.Addrs), err)
	must(os.WriteFile(filepath.Join(*dir, "go-done"), []byte("done\n"), 0o644))
	for _, h := range hosts {
		h.Close()
	}
}
