# spec 硬化第三轮：截断、旧 term 复制与全新的安全证明架构

> 2026-09-07 起。输入：alignment §4.6 的 H1–H6。本轮把 spec 从"无截断、只尾部追加、
> leader 只复制本 term 条目"的简化模型推到 raft.tla 的真实日志模型，并**重建**日志相关的
> 安全证明——旧证明的骨架（LogAppendOnly、状态式 EntryCommittedAt）在截断下不成立，
> 且本就带 13 处 `assume`（term 归纳未闭合）。

## 0. 为什么范围比 H1–H6 更大

逐效果对账 follower 追加路径时又挖出两项硬阻塞：

| # | raft-rs 行为 | 闭不上的原因 | 修法 |
|---|---|---|---|
| H7 | 新 leader 把**旧 term** 的条目复制给落后的 follower（`send_append` 从 next_idx 起发） | `LSendAppendEntries` guard `log[prev].term == current_term`；spec 消息不携带条目自身的 term，follower 记入的 term 会错 | `AppendEntries` 增加 `entry_term`；新动作 `LSendAppendEntriesAny`；`LSendAppendEntriesAdvance` 放开 guard |
| H8 | `step` 丢弃 `m.term < self.term` 的 AppendResponse | 原子层 `LHandleAppendResponse` 不查 term（§4.5 有意未挂，因无截断时旧 match 仍有效）。有截断后旧 term 的 match 会**不安全**（follower 可能已被截断） | 分支级 guard `rt == s.current_term`；oracle 引理相应限定 |

同时决定把 H3（commit_by_vote）和 H5（VoteResponse 字段）一起做：消息类型反正要动一次
（transpiled 谓词重生成一次），把 wire↔spec 的消息视图一次做成双射。

## 1. spec 改动（`types.rs` / `raft.rs` / `raft_refinement.rs`）

消息（与 raft-rs 的 MsgRequestVote/MsgRequestVoteResponse/MsgAppend/MsgAppendResponse 一一对应）：

```
RequestVote    { term, candidate, last_log_index, last_log_term, commit, commit_term }
VoteResponse   { term, granted, voter, commit, commit_term }          // 拒票携带 commit 信息，赞成票为 0/0
AppendEntries  { term, leader, prev_index, prev_term, entry_term, value, has_entry, leader_commit }
AppendResponse { term, success, match_index, follower }               // 不变
```

transpiled 谓词只改消息构造/解构（LTimeout、LGrantVote、LSendAppendEntries、LHandleMessage），
语义不变；`raft_gen.rs`/`types_gen.rs`/`message.rs` 重生成。

新原子动作（精化目标专用，不 transpile）：

| 动作 | guard | 效果 |
|---|---|---|
| `LFollowerAppendEntriesAny(ae_term, leader, idx, prev_term, entry_term, value, has_entry, lc)` | `ae_term ≥ term`；`prev_log_ok`；`has_entry ∧ idx < len ∧ log[idx].term ≠ entry_term ⟹ idx ≥ commit_index`（raft-rs `conflict ≤ committed ⟹ fatal` 的对偶） | log := 无条目→不变；idx == len→push；term 相同→不变（H1）；否则 `take(idx).push`（H2）。commit := `max(ci, min(lc, idx+count))`（raft-rs `maybe_append` 的 last_new_index 公式）。响应 success/match = idx+count。step-down 语义同 LFollowerAppendEntries |
| `LFollowerStaleAppend(ae_term, idx)`（H4） | `ae_term ≥ term ∧ idx < commit_index` | 状态除 step-down 外不变；响应 match = commit_index |
| `LSendAppendEntriesAny(f, entry_term, value, prev, prev_term, has_entry, lc)`（H7） | Leader；日志一致性 guard（条目 = `log[prev]` 含其自身 term）；`0 ≤ lc ≤ commit_index`（心跳用 `min(matched, committed)`） | 状态不变；发消息 |
| `LSendAppendEntriesAdvance`（改） | 同上 + has_entry | 同上 + `next_index[f] := prev+2` |
| `LCommitByVote(commit, commit_term)`（H3） | `commit > ci ∧ commit ≤ len ∧ log[commit-1].term == commit_term` | `commit_index := commit` |

分支级 guard 变化：`LHandleAppendResponse` 加 `rt == s.current_term`（H8）。LNextAtomic 16 → 20 分支。

## 2. 证明架构：历史变量 + 三条骨干不变量

分布式状态增加 ghost 历史（由步进关系确定性定义，`ghost_step`）：

| ghost | 含义 | 更新 |
|---|---|---|
| `term_log: Map<T, Seq>` | term T 的 leader 的日志 | 步后 `s_` 为 Leader ⟹ `insert(T, s_.log)` |
| `term_leader: Map<T, id>` | term T 的 leader | 同上 |
| `term_voters: Map<T, Set>` | 当选时的 votes_granted | BecomeLeader |
| `term_commit: Map<T, int>` / `term_commit_quorum: Map<T, Set>` | leader 在 T **以 leader 身份**提交到的位置及其复制多数派 | BecomeLeader 置 (0, servers)；AdvanceCommitIndex 置 (N, replicators(s, N)) |
| `vote_log: Map<(v,T), Seq>` | 投票时的日志快照（**首次**投票；BecomeLeader 也为自己记一份） | 发出 granted VoteResponse / BecomeLeader |
| `pre_election_votes: Set<(v,T)>` | 投票时 T 尚无 leader | 同上，条件 `T ∉ term_log` |
| `commit_log: Seq` | 全局已提交前缀 | AdvanceCommitIndex 到 N > len 时 `:= s_.log.take(N)` |

骨干不变量：

- **LFL（LogFromLeader）**：`i.log[k].term == T ⟹ T ∈ term_log ∧ i.log.take(k+1) == term_log[T].take(k+1)`；
  对 `term_log[·]` 自身（TLC）、`vote_log` 快照、`commit_log` 同样成立。⟹ LogMatching 是推论。
- **LCG（LeaderCompletenessGhost）**：`T < U` 均在 term_log ⟹ `term_log[U].take(term_commit[T]) == term_log[T].take(term_commit[T])`。
- **SCP（ServerCommitPrefix）**：`i.log.take(i.ci) == commit_log.take(i.ci)`，且 `∃ T_i ≤ i.term: i.ci ≤ term_commit[T_i]`。⟹ StateMachineSafety、GetCommittedLog 单调是推论。

消息不变量改写为对 `term_log`/`commit_log` 的陈述（AE 内容 = `term_log[T]` 片段且 `lc` 指向已提交前缀；
RequestVote/VoteResponse 的 commit 信息指向已提交前缀；leader 的 `match_index[f]` 有对应的 AR 包）。

**截断下的时间论证**用两条条件不变量承载（"要么仍一致，要么已被某个中间 term 的 leader 截断"）：

- **ARCurrent**：`AR{T, m, w} ∈ net ⟹ ∀ m' ≤ m: w.log.take(m') == term_log[T].take(m') ∨ ∃ T'' ∈ (T, w.term] ∈ term_log 与 term_log[T] 在某 j < m' 处 term 冲突`；
- **ARVote**：同上但对 `vote_log[(w,U)]`（U > T，pre-election），冲突项 T'' ∈ (T, U) **严格**。

**commit-transfer 引理**（`decreases U`）：`T < U`，`N ≤ term_commit`-候选且 `term_log[T][N-1].term == T`，
复制多数派 Q 与 `term_voters[U]` 相交于 w；ARVote 的冲突项落在 (T, U) 内，由归纳假设排除；
于是 w 投票时持有 `term_log[T].take(N)`；`candidate_log_ok` + LFL/TLC 推出 `term_log[U].take(N) == term_log[T].take(N)`
（`log[N-1].term == T` 这一 guard 恰在此处保证 `L_U` 的末 term ≥ T——即 Figure 8 的排除点）。
LCG 的两个归纳情形（新 leader 当选、leader 推进 commit）都调用它。

## 3. 文件计划

- `state_machine.rs`：ghost 字段与 `ghost_step`；`RaftMessageAction` 绑定新消息字段（含 strict
  FollowerAppendEntries 的 `has_entry ⟹ entry_term == term`）；`RaftActionProduces` 20 分支。
- `log_invariants.rs`（新）：§2 的不变量定义 + 归纳引理；`commit_transfer.rs`（新）：递归引理。
- `invariants.rs`：保留选主部分（ElectionSafety 及票集引理）；删除 LogAppendOnly 系（LLLE、ETLW、
  ETHVQ、旧 LC、MILA/MIB/ARLA/AEI/AELCB、VoteLogLen*、RequestVote/VoteResponse Summary*）。
- `committed.rs`：前缀保持改用 SCP。
- `ghost_log.rs`：新标签 + `label_compatible` 绑定 + H6 放宽；`ghost_log_exp.rs`/`ghost_log_support.rs`/
  `host.rs`/`message.rs`：消息字段跟进。

## 4. 落地状态（2026-09-08）

- spec：§1 全部落地。额外的两处修正：`LCommitByVote` 增加 `vote_term ≤ current_term`（raft-rs 先做
  term 前奏）和 `!(role is Leader)`（raft-rs 对 leader 早退）；网络模型给 leader 的发送加了目标
  地址（`RaftActionProducesT` 的 `target`，对应 raft-rs `Message.to`），心跳的 commit 上界只对
  目标 follower 有意义。
- 旧 spec 的两处不安全点（本轮证明时暴露，此前被 composite 层控制流掩盖、safety 证明里以 assume
  跳过）：(a) 心跳/无条目 AppendEntries 的 leader_commit 无上界，follower 可能提交自己未经核对的
  尾部——现 `LSendAppendEntriesAny` 要求 `heartbeat_commit_ok`（`commit ≤ match_index[follower]`，
  即 raft-rs 的 `min(matched, committed)`），strict 发送分支在 LNextAtomic 层挂同样 guard；
  (b) strict `LFollowerAppendEntries` 无条目时按 `min(commit, log.len())` 提交——现分支级 guard
  `!has_entry ⟹ prev == 0`（只作心跳视图），prev>0 的空追加走 `LFollowerAppendEntriesAny`
  （`min(commit, prev)`）。oracle 引理相应限定域（`oracle_domain` / `oracle_send_domain`）。
- 证明：`refinement_proof/` 新增 log_invariants.rs（§2 不变量 + 派生 LogMatching/SMS）、
  commit_transfer.rs（term 归纳）、step_kinds.rs（20 分支分类）、log_induction*.rs（逐不变量
  归纳，按主题分文件；每个引理只带它用到的不变量，避免 rlimit）。invariants.rs 删去
  LogAppendOnly 系的约 8k 行；保留选主部分。旧证明的 13 处 `assume` 消除，本轮无 assume。
- 标本（ghost_log_exp.rs）：只闭合单 term 片段；旧 term 条目、prev>0 的空追加、旧 term 的成功
  响应按 stutter 丢弃；心跳发送限 `commit_index == 0` 或已确认。
- 模型检查基线：Raft 首个 blocker 变为消息域展开（8 字段 AppendEntries，256 > 200），
  `docs/model_checker_status.md` 与 fixture 同步。

全 crate 门：**1,743 项验证，0 错误，0 auto-trigger 注记**（钉住版 0.2026.08.02）；transpiler 集成测试
（含 raft 重生成一致性）通过。

## 5. 欠账与边界

- 无（H1–H8 全部纳入）。
- 心跳 ↦ strict `LFollowerAppendEntries(prev=0, has_entry=false)`（commit 公式 `min(lc, len)` 与
  `handle_heartbeat` 的 `commit_to(m.commit)` 一致）；空 MsgAppend ↦ `LFollowerAppendEntriesAny`
  （公式 `min(lc, idx)`）。
- composite（transpiled）spec 保持"单 term 片段"：`LHandleMessage` 忽略 `entry_term`；oracle 引理对
  AppendEntries 限定 `entry_term == term`，对 AppendResponse 限定 `term == current_term`。
