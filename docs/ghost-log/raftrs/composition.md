# raft-rs 端口的组合定理（A4）

日期：2026-09-08。落点：`src/protocol/Raft/ghost_log_compose.rs`（方法层，与实现无关）、
`src/ports/raftrs/compose_bridge.rs`（端口 → 证书的桥）、`src/protocol/Raft/ghost_log.rs`
（Entry 带路由字段 + `routed` 谓词）、`src/ports/raftrs/coupling.rs`（索引空间 `rank`）。

## 0. 结论

A3 之后每个节点只证明了**自己的** ghost log 满足 `log_inv ∧ fully_closed ∧ wf`，即
`theorem_log_refines` 给出的单节点行为。A4 补上从 N 份单节点证书到**分布式模型行为**
（`refinement_proof/state_machine.rs` 的 `IsValidRaftBehavior`）的定理，于是分布式安全证明
（`lemma_invariant_holds_throughout_behavior` ⇒ `RaftSafetyInvariant`：选举安全、日志匹配、
状态机安全）对 raft-rs 端口的任意因果调度成立。三条定理：

```
theorem_compose(logs, n, sched):
    certs_ok(logs, n) ∧ sched_ok(logs, n, sched) ∧ causal(logs, n, sched)
    ⟹ IsValidRaftBehavior(behavior_of(logs, n, sched))

theorem_compose_safety(logs, n, sched, k):  同前提 ⟹ RaftSafetyInvariant(ds_at(logs, n, sched, k))

Raft::lemma_node_cert(&self):  self.inv() ⟹ node_cert(self.log@, |voters|, rank(voters, id))
```

全 crate 复验（A4 时）：pinned 0.2026.08.02 与 rolling 0.2026.09.08 均 1832 verified / 0 errors，
auto-trigger note 0；差分测试与 transpiler 回归不受影响。

## 1. 三个前置改动

### 1.1 索引空间：`rank`

分布式模型要求 `server_constants[i].my_id == i`、`servers == range(0, N)`，raft-rs 的 id 是
任意非零 u64。端口在 ghost 层取 **rank**：`rank(voters, id) = |{x ∈ voters : x < id}|`，
`unrank` 为其逆。所有视图从 id 换算成 rank：`state_view.voted_for`、`votes_view`（V1）、
`match_view`（V2，键 `rank as u64`，值经 `unrank` 读 progress）、`msg_view` 的 from 字段、
`rv_view.candidate`、动作标签里的 `candidate_id` / `voter` / `follower`；`c_bound` 变为
`my_id == rank(voters, id) ∧ servers == range(0, |voters|)`；`gate` 增 `voters ∋ id`
（`new_gated` 在 exec 里检查，否则 `ConfigOutsideGate`）。证明侧新增
`lemma_rank_bounds` / `lemma_rank_injective` / `lemma_unrank_rank` / `lemma_rank_le_id`
（rank ≤ id，故可安全转 u64）、`lemma_idx_view_len` / `lemma_idx_view_range`（voters 的 rank 集
恰是 `range(0, N)`，用于多数派计数）；`match_view` 用 `Set::map_by(rank_key, unrank_key)`
（vstd 的 `map` 是 closed 的 exists 接口，`map_by` 给出无 exists 的成员判定）。

同一配置下每个节点算出的 rank 相同，这是"静态配置"假设的一部分（成员变更是 A9）。

### 1.2 Entry 带路由：`Recv(src, m)` / `Send(dst, m)`

分布式模型的网络是 `Set<LRaftPacket{src, dst, msg}>`，且新包的 dst 受路由约束
（响应回到 `received_from`，leader 推送到 `target`，广播任意）。ghost log 的 Entry 因此带上
端点（spec 消息本身无 to/from）：`Recv(src, m)` 记发送方的 rank，`Send(dst, m)` 记目的 rank。
`label_compatible` / `sends_between` 对端点不敏感（模式 `Recv(_, ..)`）。新增路由谓词：

- `dst_ok(label, trigger, dst)`：`SendAppendEntries{follower}` ⟹ `dst == follower`；
  Timeout / ClientRequest / AdvanceCommitIndex / BecomeLeader / LoseElection ⟹ 任意；
  消息触发的动作 ⟹ `dst == trigger 的 src`；
- `segment_routed(log, i, j)` / `routed(log)`（每个闭合段的 Send 都满足 `dst_ok`）、
  `seg_dsts_ok(log, label)`（close 的第三张票：开放段的 Send 去向与标签一致）；
- `lemma_routed_empty` / `lemma_routed_push_non_close` / `lemma_routed_push_close`。

`routed` 进入端口的 `inv_core`；`close_seg(_if)` 新增 `seg_dsts_ok` 前置；ghost 操作维护
`seg_sends_to(log, d)`（开放段所有 Send 去 d）：`ghost_send(dst)` 从空段建立、`ghost_set`
保持；close 处用 `lemma_seg_dsts_ok_no_sends`（无 Send 的段）或 `lemma_seg_dsts_ok_to`
（响应段：`dst == rank(m.from)`）。RequestVote 广播在 log 里是一条 `Send(0, rv)`，Timeout 的
`dst_ok` 为真，组合时展开成 N 个包。

`wire_ok`（E1）相应变为 `wire_recorded(m)`：`∃ k, d: log[k] == Send(d, msg_view(voters, m))
∧ (m 是 RequestVote ∨ d == rank(voters, m.to))`——wire 消息的 `to` 与 log 里记的 dst 一致。

### 1.3 B20：建模消息来自已配置 voter

`step_pre` 增 `modeled_msg_type(m) ⟹ progress ∋ m.from`（原先只对三种响应要求），
`valid_incoming` 同步判定。rank 对非 voter 无意义，组合定理按发送方 rank 索引包。

## 2. 组合定理的构造

| 概念 | 定义 |
|---|---|
| `cluster_c(n, i)` | `LConstants{servers: range(0,n), quorum: n/2+1, my_id: i}` |
| `node_cert(log, n, i)` | `log_inv(log, cluster_c(n,i)) ∧ fully_closed ∧ wf ∧ routed` |
| 段 k | `boundaries(log)[k] .. boundaries(log)[k+1]`；`seg_label/pre/post/sent/trig` 由此读出；`lemma_boundaries_adjacent` 证相邻边界即 `adjacent_boundaries` |
| `seg_recv` / `seg_target` | 消息触发的标签 ⟹ `Some(trigger.src)`；`SendAppendEntries{follower}` ⟹ `target = Some(follower)` |
| `seg_pkts(i, n, log, k)` | Timeout 段：每条 sent × 每个 dst（`bcast_pkts`）；其余：按 `Send(d, m)` 直投（`dir_pkts`） |
| 调度 `sched: Seq<int>` | 第 k 步由 `sched[k]` 执行其第 `count(sched, sched[k], k)` 段；`sched_ok`：每步的节点还有段可执行 |
| `ds_at(logs, n, sched, k)` | 折叠：`ds_init`（全 `init_state`、空网络、空历史）→ `ds_step`（更新该节点状态、网络并入 `seg_pkts`、历史变量按 `ghost_step` 方程推进） |
| `causal(logs, n, sched)` | 环境假设：消息触发的段执行时，其 `seg_pkt = {src, dst: i, msg}` 已在 `ds_at(k).network` 里 |

证明骨架：`lemma_seg_facts`（证书 ⇒ 段的 `action_holds` / `label_compatible` / `dst_ok`）→
`lemma_seg_action`（17 个标签逐个映射到 `RaftActionProducesT` 的分支；消息触发的标签经
`label_compatible` 把参数钉到 Recv 的载荷，得 `RaftMessageAction`）→ `lemma_ds_step_next`
（一步 = `RaftDistributedNext`：帧、网络单调、新包 `src == i ∧ dst ∈ range ∧ msg ∈ sent ∧
routed`、`ghost_step` 按构造成立；同时保持折叠不变量 `ds_props`：状态 = 各自 log 在
`count` 处的回放、网络包端点在范围内）→ `lemma_ds_at_props` 归纳 → `theorem_compose`。

## 3. 假设清单（信任边界）

1. **传输只投递真包**（`causal`）：宿主交给 `step_checked` 的每条 wire 消息，是某个验证节点
   此前 `msgs` 里的一条（E1 保证它是该节点 log 里某个 `Send` 的拷贝，且 `to` 与 dst 一致），
   并投给它的 `to`。重复、乱序、丢失都允许（网络集合单调，`causal` 只要求"曾发过"）。
   这是不可在节点内证明的环境假设：节点看不到别的节点。
2. **静态同配置**：所有节点的 `voters` 相同（rank 一致）。成员变更出界（A9）。
3. **调度 = 段的全局次序**：`sched` 是各节点 close 的某个线性化。单节点内段按 log 顺序，
   跨节点任意；因果假设是对这个次序的唯一约束。
4. 节点内已有的信任基不变（`coupling.md` §7：storage trait、FFI、`Raft::new`）。

## 4. 未做 / 后续

- ~~宿主实例化~~：A6 做了（2026-09-23，`port-audit.md` §11）：每节点一进程、TCP 传输，
  `sched` 就是各进程事件循环的实际次序，`causal` 由"只投递对端 `Ready` 发出的帧"保证。
- `ds_at` 的网络对 Timeout 段展开 N 个包，比 raft-rs 实际发的 N−1 条多一条自投包；
  模型允许多包（网络是超集），不影响安全性。
