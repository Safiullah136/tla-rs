exchange 1000000 200 -w 1: where the wall-time differences come from (perf.md §6.7).
Builds: orig2/fork2 = package 2 (original at the pin, fork of d1942189, both `cargo build --release --examples -p timely`);
orig1/fork1 = package 1 (original workspace-wide build, fork of c4b62388); -al = both rebuilt with
RUSTFLAGS="-C llvm-args=-align-loops=64".
  callgrind-cachesim.txt  exchange 1000000 20 -w 1 under callgrind --cache-sim --branch-sim: so1/so2 = orig1/orig2,
                          sf1/sf2 = fork1/fork2 (instructions, cache and branch behaviour equal)
  {io1,io2,if1,if2}.hot.txt  the hot loop (90% of instructions), disassembled with addresses and symbols stripped;
                          io1 = io2 and if1 = if2 byte for byte; orig and fork differ only in stack offsets (8 bytes).
                          Loop start mod 64: io1 48, io2 0, if1 0, if2 32
  counters.txt            perf stat on the c7i.8xlarge (groups A, B, C, 2 repetitions), the six builds, taskset -c 2
