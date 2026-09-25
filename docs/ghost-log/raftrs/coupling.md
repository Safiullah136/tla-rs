# raft-rs 的耦合设计（A3）：视图、发射规则、落点与边界条件

> 2026-09-08 作为 A3 的施工图写成，A3 完成后即耦合层 `src/ports/raftrs/coupling.rs` 的设计说明。
> 对象：`src/ports/raftrs/` 在配置门（`port-audit.md` §3.3）下可达的核心路径；目标：
> `src/protocol/Raft/raft.rs` 的 17 个动作。判据是闭合性透镜：**每一次标记字段写入、每一次 `msgs`
> 入队，都要有一个归属动作**；没有归属的写入或发送是硬阻塞，只有未标记字段写入的段是 stutter
> （回滚开组）。§3 的每一行就是代码里一个 `ghost_set` / `close_seg` 的落点。

## 0. 结论

核心路径全部闭合：17 个动作全部有 raft-rs 落点，条件是 §1 的三条视图约定、§2 的发射规则 E1、
§5 的一处 spec 放宽（B1）和一组网络边界条件（B4–B30，在 `step_pre` 里声明、`valid_incoming` 里判定；B27 是 API 契约，B30 是配置门）。
不变量 `inv = wf ∧ gate ∧ c_bound ∧ coupled ∧ role_inv ∧ wire_ok ∧ routed ∧ log_inv ∧ fully_closed ∧ log wf`；
`RawNode::wf` 含 `raft.inv()`，宿主循环的每个出口 log 全闭合。

## 1. 状态字段对表

raft-rs 字段 ↦ spec `LState` 字段。标记字段是插桩要打 `Set` 的；未标记字段是实现
私有状态，写入不进 ghost log。

| spec 字段 | raft-rs 落点 | 视图 | 备注 |
|---|---|---|---|
| `current_term` | `RaftCore.term` | 直接 | `reset(term)` 写 |
| `role` | `RaftCore.state` | Follower/Candidate/Leader 直接；PreCandidate 门外 | `become_*` 写 |
| `has_voted` / `voted_for` | `RaftCore.vote` | `vote != INVALID_ID ⇔ has_voted`，`voted_for = vote` | `reset` 清、`become_candidate` 置自己、`step` 投票路径置 from |
| `log` | `RaftLog`（unstable + store） | `RaftLog::log_view`（A3 α 已有） | `append` / `maybe_append` 写；`stable_entries` 不改视图 |
| `commit_index` | `RaftLog.committed` | 直接 | `commit_to` / `maybe_commit` 写 |
| `votes_granted` | `prs.votes: HashMap<u64,bool>` | **V1 角色冻结视图**（§1.1） | `record_vote` 写，`reset_votes` 清 |
| `match_index` | `prs.progress[id].matched` | **V2 leader 冻结视图**（§1.1） | `maybe_update` 写，`reset` 清 |
| `next_index` | `prs.progress[id].next_idx` | **V3 ghost 影子**（§1.1），不耦合 | 只在三个动作闭合时写影子 |
| `config` | `prs.conf.voters.incoming` | **V5**（A9）`idx_view(universe, voters)`：voters 在静态 universe 里的 rank | `apply_conf_change` 写（`Set Config`）；构造时 `LoadConfig` |
| `conf_index` | 无（raft-rs 只有 `pending_conf_index`） | **V5** ghost 影子 `conf_g` | `apply_conf_change` 写（`Set ConfIndex`）；gate：`(conf_g, applied]` 无配置条目 |

未标记（实现私有，写入不记账）：`leader_id`、`election_elapsed`、`heartbeat_elapsed`、
`randomized_election_timeout`、`lead_transferee`、`pending_conf_index`、`read_only`、
`read_states`、`pending_request_snapshot`、`uncommitted_state`、`max_committed_size_per_ready`、
`RaftLog.applied` / `persisted` / unstable 的窗口结构、`Progress` 的 `state` / `paused` /
`ins` / `recent_active` / `committed_index` / `pending_snapshot` / `commit_group_id`、
`prs.conf`、`prs.votes` 里值为 false 的条目（拒票计数）。

### 1.1 三条视图约定

raft-rs 在角色切换时用 `reset()` 清空 `prs.votes` 和所有 `matched`，spec 却让这两个
字段跨角色保留（`LBecomeLeader` 保留 `votes_granted`，`LStepDown` 保留 `match_index`，
与 raft.tla 一致）。直接耦合闭不上，用"角色冻结"视图解决，不改 spec：

- **V1 `votes_granted`**：ghost 集合 `votes_g`。Candidate 期间 `votes_g == {id | prs.votes[id] == true}`
  （不变量，每次 `record_vote` 后同步写 `Set(VotesGranted)`）；`become_leader` 时冻结
  （`reset_votes` 清了具体值，视图不动，正好是 `LBecomeLeader` 的 `votes_granted: s.votes_granted`）；
  Follower 期间 `votes_g == ∅`（`LStepDown`/`LLoseElection` 都置 ∅，与 `reset_votes` 一致）。
- **V2 `match_index`**：ghost 映射 `match_g`。Leader 期间
  `match_g == {id ↦ matched | id ≠ self ∧ matched > 0}`（`maybe_update` 后同步 `Set(MatchIndex)`）；
  离开 Leader 时冻结（`LStepDown` 保留），`become_leader` 的 `reset` 把 matched 全清零，
  视图正好是 ∅（`LBecomeLeader` 的 `match_index: ∅`）。丢掉 self：raft-rs 的 self.matched
  是 `persisted`，spec 的 `replicator_count` 无条件计入 self，两边都不需要它。
- **V3 `next_index`**：spec 里没有任何 guard 读 `next_index`，它只是账面。做成纯 ghost
  影子 `next_g`，不与 `Progress.next_idx` 耦合：`LBecomeLeader` 置 ∅、`LHandleAppendResponse`
  写 `insert(f, m+1)`、`LHandleAppendReject` 写 `insert(f, clamp(next_idx, 1, len+1))`。
  发送时不动影子，所以每次发送都闭合 `LSendAppendEntries` 而不是 `…Advance`（§5 B5）。

## 2. 消息视图与发射规则

### 2.1 消息字段汇率

| raft-rs | spec | 备注 |
|---|---|---|
| `MsgRequestVote{term, from, index, log_term, commit, commit_term}` | 两个分量：`RequestVote{term, candidate: from, last_log_index: index, last_log_term: log_term}` + `CommitInfo{term, commit, commit_term}`（`msg_view_at`，`ci_view`） | `campaign_kind` 构造；第 1 分量是同一 Tick 组里 `LShareCommit` 的那条广播包（2026-09-24 起；此前 commit 字段在 `RequestVote` 里） |
| `MsgRequestVoteResponse{term, from, reject, commit, commit_term}` | 两个分量：`VoteResponse{term, granted: !reject, voter: from}` + `CommitInfo{term, commit, commit_term}` | 同意路径 commit 字段为默认 0/0（一次空的分享）；第 1 分量在发 wire 消息前先记成 `LShareCommit` 段 |
| `MsgAppend{term, from, index, log_term, entries, commit}` | `AppendEntries{term, leader: from, prev_index: index, prev_term: log_term, entry_term: entries[0].term ∣ 0, value: value_view(entries[0].data) ∣ 0, has_entry: len == 1, leader_commit: commit}` | 配置门 `max_size_per_msg = 0` 使 `entries()` 至多返回一条（`limit_size` 首条必留） |
| `MsgHeartbeat{term, from, commit, context}` | `AppendEntries{term, leader: from, prev_index: 0, prev_term: 0, entry_term: 0, value: 0, has_entry: false, leader_commit: commit, read_ctx}`；**A8**：`read_ctx` 在 `context` 非空时是 `ctx_view(context)`，否则 0（2026-09-25 前带 context 的心跳读作两个分量，第 1 分量是 `ReadProbe`） | 心跳视图；`ctx_view` 是字节串到整数的单射编码，非空串的值 ≥ 1（`coupling.rs`） |
| `MsgAppendResponse{term, from, index, reject, reject_hint, log_term, commit}` | `AppendResponse{term, success: !reject ∧ index > 0, match_index: if reject { 0 } else { index }, follower: from}` | 拒绝时 `index`（= 请求的 prev）、`reject_hint`、`log_term` 合法遗忘；`commit` 合法遗忘。**A7-2**：非拒绝但 `index == 0` 的应答不声称任何 match（raft-rs 对低任期 leader 的回应、对 prev 0 空 AE 的接受应答同此 wire 形状），读作 `LRejectAppendEntries` 的 0 拒绝（spec 第四守卫） |
| `MsgHeartbeatResponse{term, from, commit, context}` | `AppendResponse{term, success: true, match_index: 0, follower: from, read_ctx}`，`read_ctx` 同上（**A8**；2026-09-25 前第 1 分量是 `ReadAck`） | 与 `LFollowerHeartbeat` 的应答一致；`read_ctx` 不为 0 时 leader 另开一个 Recv 组闭 `LReadRecvAck` |
| `MsgReadIndexResp{term, from, to, index, entries}`（A8） | `ReadIndexResp{term, ctx: ctx_view(entries[0].data), index, origin: rank(to)}` | 转发读的答复；follower 侧走 `LLearnCommit(term, index, term)`（读答复自带 leader 的 commit 位置，不拆分量）；组合定理按 `origin` 路由（`pkt_dst`） |
| `MsgHup` / `MsgBeat` / `MsgPropose`（本地） | 开组触发 `Tick` | 不是网络消息，不进视图 |
| `MsgRequestPreVote{term, from, index, log_term, commit, commit_term}`（A7-2） | `CommitInfo{term: term − 1, commit, commit_term}`（一个分量：pre-vote 那一轮本身不改任何建模状态，模型只看见它带的 commit 位置） | `campaign_kind(PreElection)` 构造，`term = self.term + 1`；spec 侧是 `LShareCommit`（2026-09-24 起；此前是 `PreVote` 消息） |
| `MsgRequestPreVoteResponse{term, from, reject, commit, commit_term}`（A7-2） | 拒绝：`CommitInfo{term, commit, commit_term}`；同意：不建模（零分量消息，`msg_view_count` 为 0，收到时不开 Recv 组：`recv_modeled`） | 同意路径 commit 为 0/0（B24；现在是"同意回复当零分量消息处理"这条视图约定的前提） |
| `MsgSnapshot`、`MsgSnapStatus`、`MsgUnreachable`、`MsgTransferLeader`、`MsgTimeoutNow`、`MsgReadIndex`、`MsgCheckQuorum` | 无 | 非建模类型：零语义消息，在证书外（A7-1 的 E1）；`MsgReadIndex`（本地或转发来的读请求）在 leader 侧开 Tick 组闭合到 `LReadRequest` |

`send()` 给非投票类消息补 `m.term = self.term`，所以每条 AppendEntries / 响应的 `term`
都是发送时的当前任期，与 spec 消息的 `term` 字段一致。

### 2.2 发射规则 E1（广播 N ↦ 1）

`campaign_kind` 给每个 voter 发一条内容相同的 `MsgRequestVote`，spec 的 `LTimeout`
只发一条 `RequestVote`（spec 消息无 `to`，分布式模型里同一条语义消息可投递到任意 dst）。
`bcast_heartbeat` / `bcast_append` 给每个 follower 发的消息各不相同（commit、prev 不同），
一条对应一个 `LSendAppendEntries` 段。统一的发射耦合：

> 一个段内入队 `msgs` 的每条**建模类型**的 wire 消息，其视图等于该段某个语义 `Send`；
> 语义 `Send` 可以有 0 到 N 条 wire 副本（单节点集群的 `LTimeout` 有 0 条）。
> **A7-1（2026-09-22）**：非建模类型的 wire 消息（pre-vote 两种、转发的 MsgPropose、
> MsgTransferLeader、MsgTimeoutNow）不承担任何义务——它是"零条语义消息"的 wire 消息
> （BR1 的 k = 0），在证书之外；接收方也不为它开 Recv 组（`step` 的 `wire` 旗按建模类型判定，
> 不再按 `term != 0`）。代码：`wire_ok = ∀ m ∈ msgs. wire_msg_ok(m)`，`wire_msg_ok(m) =
> modeled(m) ⟹ from == id ∧ wire_recorded(m)`；新引理 `lemma_wire_ok_unmodeled`。

安全证明的网络模型只要求网络里的包来自 `sent_packets`（子集 + 路由），少副本合法；组合定理
只按 log 里的 `Send` 构造网络，非建模消息从不出现在 log 里，所以对它的放宽不触及定理。

> **A7-5 BR1（2026-09-22）：捆包视图**。带 k ≥ 2 条 entry 的 `MsgAppend` 是 k 条语义消息
> `msg_view_at(m, i)`（第 i 条：prev = index + i，prev_term = entries[i−1].term，载荷 entries[i]，
> term / leader / commit 同）；`msg_view(m)` 是第 0 条。E1 按分量：`wire_recorded(m) =
> comps_recorded_in(log, m, msg_view_count(m))`（递归定义，无量词，等 log 之间按同余传递），每个
> 分量在 log 里有自己的 `Send`。leader 侧 `ghost_emit` 对每条消息记 k 个 (Tick, Send, Close) 段
> （`emit_msg` / `lemma_emit_msg`），每段闭 `LSendAppendEntries`（`lemma_leader_send_action_at`）；
> `append_send_ok` 改为"entries 是日志里自 prev + 1 起的连续一段"，条数不限。
>
> **A7-5 BR2：ghost 分解**。follower 的 `maybe_append` 只写两次（日志、commit），k ≥ 2 时
> `ghost_accept_append` 把这条消息的 Recv 组换成 k 个已闭合的组：第 i 组 `(Recv_i, Set(RaftLog,
> state_i.log), Set(CommitIndex, state_i.commit), Send(resp_i), Close(FollowerAppendEntries_i))`，
> 第 0 组沿用 `step` 开的 Recv；中间状态 `append_state(s0, m, i)` 纯 ghost（按 spec 的
> `ae_log_after` / `ae_commit_after` 逐条迭代），只在出口要求等于 exec 状态。健全性来自两条引理：
> `lemma_append_decomposition` —— 每个分量的 `prev_log_ok` / `truncate_ok` 成立（冲突前的分量逐位
> 匹配、冲突分量截断在 commit 之上、之后的分量追加在末尾），且第 k 步的日志 / commit 正是
> `maybe_append` 的 `take(conflict−1) + entries[conflict..]` 与 `max(commit, min(lc, prev+k))`；
> `lemma_append_groups` —— k 个组各自满足 close 的义务（标签字段 = 分量字段，回应发回 src）。
> 前 k−1 个回应 0 份 wire 副本；wire 上那条回应（index = prev + k）就是 resp_{k−1}，已在 log 里
> （`lemma_wire_ok_copy`）。prev 不匹配时只收第 0 个分量（`LRejectAppendEntries`），其余分量不收
> （包留在网络里，合法）；`m.index < committed` 的捷径同样只收第 0 个。
> 一条 entry 或空追加走原路径不变（`lemma_follower_append_action`）。
> **没有 swap**：中间没有可观察点，所有写都推到出口对账（roadmap §3 的判据）。

## 3. 逐路径清点

记号：`[X]` = 标记字段写入（`Set`），`(x)` = 未标记写入，`→ M` = 入队，`⇒ A` = 段闭合到动作 A。
每个 handler 是一个组；组内可有多段；无 `Set`、无 `Send` 的组回滚（stutter）。

### 3.1 `step` 前奏（所有网络消息）

| 分支 | 效果 | 归属 |
|---|---|---|
| `m.term > self.term` | `become_follower(m.term, ·)`：`reset` → `[term := m.term] [vote := 0] (timers, leader_id, ...) [votes := ∅]`（V1：Follower 视图 ∅）`(每个 progress reset)`（V2：离开 Leader 冻结；非 Leader 视图不动）；`[state := Follower]` | ⇒ `LStepDown(new_term = m.term)` |
| `m.term < self.term`，其余类型 | 不回应，直接 return（组回滚） | stutter（spec 允许 `LRejectVote`/`LRejectAppendEntries` 的过期任期分支，raft-rs 选择不发） |
| `m.term > self.term`，`check_quorum` 且 lease 未过期的 (Pre)Vote（A7-4） | 忽略，不改任期，`settle` 回滚组 | stutter |
| `m.term < self.term`，`pre_vote` 下收到低任期 leader 的 Append / Heartbeat（A7-2） | `→ MsgAppendResponse{term: self.term}`（index 0，非拒绝） | ⇒ `LRejectAppendEntries`（第一守卫 `ae_term < current_term`；视图把 index 0 的非拒绝应答读作 0 拒绝） |
| `m.term < self.term`，PreVote（A7-2） | `→ MsgRequestPreVoteResponse{term: self.term, reject}`（commit 0/0） | ⇒ `LShareCommit(0, 0)`：一次空的分享，状态不变 |
| `m.term > self.term`，PreVote 或已同意的 PreVoteResponse（A7-2） | 任期不动（raft-rs 注释：pre-vote 不改任期） | 无前奏动作；`term_prelude_msg` 把这两种消息排除在"前奏之后 `m.term == term`"之外 |
| `m.term == self.term` | 无 | — |

### 3.2 选举

**`tick_election`（Tick）**：`(election_elapsed++)`；到期且 `promotable` → `(election_elapsed := 0)` → `hup` → `campaign_kind(Election)`：

| 步骤 | 效果 | 归属 |
|---|---|---|
| `become_candidate` | `reset(term+1)`：`[term += 1] [vote := 0]`（随后）`[vote := self]` `[votes := ∅]` `(progress reset)`；`[state := Candidate]` | 与下一行合为一段 |
| `poll(self, true)` | `[votes := {self}]`（V1） | ⇒ `LTimeout`（与上一行同段；`sent` 见下行） |
| 对每个 voter ≠ self | `→ MsgRequestVote{term, last_index, last_term, commit, commit_term}` | 语义 `Send(RequestVote)`（`LTimeout` 段）+ `Send(CommitInfo)`（紧接着的 `LShareCommit` 段，同一 Tick 组），wire 副本 N 条，各两个分量（E1） |
| `poll` 直接 Won（单节点） | 见 3.2 `become_leader` | 同组内继续闭合 `LBecomeLeader`、`LClientRequest` |

`hup` 里 `has_unapplied_conf_changes` 是纯读（门内恒 false）；Leader 收到 MsgHup 直接 return（stutter）。

**`step` 的 `MsgRequestVote` 分支**（前奏之后，`m.term == self.term`）：

| 条件 | 效果 | 归属 |
|---|---|---|
| `can_vote ∧ up_to_date ∧ priority`（门内 priority 恒过） | 先记 `LShareCommit(0, 0)` 段（同意回复的第 1 分量：空的 commit 位置），`→ VoteResponse{term: m.term, granted}`；`(election_elapsed := 0)`；`[vote := from]` | ⇒ `LGrantVote`（guard `!has_voted ∨ voted_for == from` 由 `can_vote` 蕴含；`candidate_log_ok` = `is_up_to_date`） |
| 否则 | 先记 `LShareCommit` 段（自己的 commit 位置，拒绝回复的第 1 分量），`→ VoteResponse{term: self.term, reject, commit, commit_term}`；然后 `maybe_commit_by_vote` | ⇒ `LRejectVote`；见 **B1**（`leader_id != INVALID` 的拒绝无 spec 理由） |
| `maybe_commit_by_vote`（拒绝路径尾部） | `m.commit > committed ∧ !Leader ∧ term(m.commit) == m.commit_term` → `[committed := m.commit]` | ⇒ `LLearnCommit(info_term = m.term)`：投票消息的组已闭合，这里重开一个 `Recv(CommitInfo)` 组（消息的第 1 分量）再闭合，没采纳就回滚；`has_unapplied_conf_changes` 门内 false |

Candidate/Leader 在本任期收到 RequestVote：`vote == self` → `can_vote` 假 → 拒绝，spec 理由 2（已投他人）成立。
PreCandidate 在本任期也可授真票（`vote == 0 ∧ leader_id == 0`）：α 把 PreCandidate 映成 Follower，
`LGrantVote` 的 Follower 要求对视图成立（A7-2）。

**`step` 的 `MsgRequestPreVote` 分支**（A7-2，任期不经前奏，`m.term = 候选人任期 + 1`；视图 `CommitInfo{m.term − 1, commit, commit_term}`）：

| 条件 | 效果 | 归属 |
|---|---|---|
| `can_vote`（pre-vote 下 `m.term > self.term` 即可）`∧ up_to_date ∧ priority` | `→ MsgRequestPreVoteResponse{term: m.term, granted}`（不记 vote、不清 elapsed） | 回复不建模（零分量消息）；请求的组由 `settle` 回滚 |
| 否则 | `→ MsgRequestPreVoteResponse{term: self.term, reject, commit, commit_term}`；然后 `maybe_commit_by_vote` | ⇒ `LShareCommit`（回复就是自己的 commit 位置）；`self.term == 0` 时 raft-rs 会发 term 0（#511，**B25**） |
| `maybe_commit_by_vote`（拒绝路径尾部） | 同 RequestVote | ⇒ `LLearnCommit(info_term = m.term − 1)`（视图里的任期就是候选人自己的）；`m.term − 1 > self.term` 时 spec 的 `info_term <= current_term` 不成立，**B26** 把这条路径挡在边界外（2026-09-24 起比原来窄一格：`m.term == self.term + 1` 放行） |

**`campaign_kind(PreElection)`**（Tick 组，A7-2）：`become_pre_candidate`（Candidate 来的先闭 `LLoseElection`；
Follower 来的无 ghost 写：角色视图不变、计票视图恒 ∅）；`poll(self, true)` 不标记（V1 在 PreCandidate
下冻结为 ∅）；`open_tick` → `Send(CommitInfo{term, commit, commit_term})` → 闭 `LShareCommit`（pre-vote 请求的全部内容）；wire 副本 N 条。单节点直接 Won：
`settle` 回滚空组，再走 `campaign_kind(Election)`。

**`step_candidate` 的 `MsgRequestPreVoteResponse`**（PreCandidate，A7-2）→ `poll(from, !reject)`：

| 结果 | 效果 | 归属 |
|---|---|---|
| Pending / Lost | `(votes[from] := ·)`；Lost 时 `become_follower(term, INVALID)` 无 ghost 写 | stutter（组由 `settle` 回滚） |
| Won | `settle` 回滚本消息的空组，`campaign_kind(Election)`：与 3.2 首表相同的 Tick 组 | ⇒ `LTimeout`（+ 单节点的 `LBecomeLeader`…） |
| 之后 `maybe_commit_by_vote` | 同意应答 commit 为 0/0（B24）直接 return；拒绝应答不可能赢 | 先 `settle`（空组回滚、已闭合的保留），再按 3.2 重开 `Recv(CommitInfo)` 组：证书不依赖"拒绝不可能赢"这一计票事实 |

**`step_candidate` 的 `MsgRequestVoteResponse`** → `poll(from, !reject)`：

| 结果 | 效果 | 归属 |
|---|---|---|
| Pending，granted | `[votes += from]`（V1） | ⇒ `LReceiveVoteGranted`（`vote_term == current_term` 由前奏保证） |
| Pending，rejected | `(votes[from] := false)` | stutter（拒票计数未标记） |
| Won | `become_leader`：`reset(term)`（同任期，term/vote 不动；`reset_votes` 清具体值，V1 冻结；progress 全清零，V2 视图 ∅）；`(leader_id)`；`[state := Leader]`；`(uncommitted_state, self progress become_replicate, pending_conf_index)` | ⇒ `LBecomeLeader`（`votes_granted.len() >= quorum` 由 `tally_votes` 的 majority 蕴含，需 `c_bound`：`c.servers` = voters） |
| Won（续） | `append_entry([Entry::default()])` → `[log.push({term, empty})]` | ⇒ `LClientRequest(value_view(empty))`，同组第二段 |
| Won（续） | `bcast_append` → 每个 follower 一条 `MsgAppend` | 每条 ⇒ `LSendAppendEntries`（见 3.3） |
| Lost | `become_follower(term, INVALID)`（同任期）：`[votes := ∅]` `[state := Follower]` `(progress reset)` | ⇒ `LLoseElection` |
| 之后 `maybe_commit_by_vote(&m)` | 同 3.2 | ⇒ `LLearnCommit`（组先 `settle`，再重开 `Recv(CommitInfo)`；刚当选的 Leader 直接 return） |

**`step_candidate` 的 `MsgAppend` / `MsgHeartbeat`（同任期）**：`become_follower(m.term, from)`
同任期 → `[votes := ∅] [state := Follower]` ⇒ `LLoseElection`（raft.tla 的 return-to-follower
分支），然后按 3.3 处理消息。

### 3.3 复制：leader 侧

**`bcast_append` / `send_append` / `send_append_aggressively` → `maybe_send_append`**（每条消息一段）：

| 情形 | 效果 | 归属 |
|---|---|---|
| `pr.is_paused()` | 无 | stutter |
| `entries(next_idx)` 得 1 条 | `prepare_send_entries`：`→ MsgAppend{index: next-1, log_term: term(next-1), entries, commit: committed}`；`(pr.update_state)`：Replicate 时 `(next_idx := last+1, ins.add)`，Probe 时 `(pause)` | ⇒ `LSendAppendEntries(has_entry, entry_term = entry.term, lc = committed)`；`ae_payload_ok` 由 `entries()`/`term()` 的函数式 ensures 给出；V3 影子不动 |
| 得 0 条且 `allow_empty`（follower 已追平，`next = last+1`） | `→ MsgAppend{index: last, log_term, [], commit}` | ⇒ `LSendAppendEntries(!has_entry, prev = last)`；prev > 0 时无心跳约束；prev = 0 只在 leader 日志为空时发生，此时 `committed = 0`，`heartbeat_commit_ok` 平凡 |
| 得 0 条且 `!allow_empty`（aggressive 循环末尾） | 无 | stutter |
| `entries()` 出错 | 门内 Storage 不压缩、不异步，不可达 | — |

**`bcast_heartbeat` → `send_heartbeat`**（每个 follower 一段）：`→ MsgHeartbeat{commit: min(pr.matched, committed)}`
⇒ `LSendAppendEntries(!has_entry, prev 0, lc = min(matched, committed))`；`heartbeat_commit_ok`：
`matched == 0` 时 `lc == 0`，否则 V2 视图 `match_index[f] == matched >= lc`。触发：`tick_heartbeat`
→ `step(MsgBeat)`（Tick 组）。

**`step_leader` 的 `MsgPropose`（Tick 组）**：`append_entry(entries)` → 每条 `[log.push]` ⇒ 一段
`LClientRequest`；`uncommitted_size` 超限 → `ProposalDropped`，stutter；然后 `bcast_append`。

**`handle_append_response`**（组触发 `Recv(AppendResponse)`）：

| 情形 | 效果 | 归属 |
|---|---|---|
| `from` 不在 progress | 无 | stutter |
| 共同前缀 | `(recent_active, update_committed)` | 未标记 |
| reject 且 `maybe_decr_to` 为真 | `(next_idx := …)`，`(become_probe)`；影子 `[next_g := insert(f, clamp(next_idx, 1, len+1))]`（V3） | ⇒ `LHandleAppendReject(new_next = clamp(...))` |
| reject 且 `maybe_decr_to` 为假（过期） | 无 | stutter |
| reject（续） | `send_append(from)` | ⇒ `LSendAppendEntries` 或 stutter（3.3 第一表） |
| success 且 `maybe_update` 为真 | `[matched := m.index]`（V2）；影子 `[next_g := insert(f, m.index+1)]`；`(state 迁移, ins.free_to)` | ⇒ `LHandleAppendResponse(new_match = m.index)`；guard `new_match <= log.len()` 见 **B4**；`term == current_term` 由前奏保证（H8） |
| success 且 `maybe_update` 为假（过期） | `(next_idx 可能抬高)` | stutter |
| `maybe_commit()` | `mci = 仲裁位`；`raft_log.maybe_commit(mci, term)` → `[committed := mci]`；`(self progress update_committed)` | ⇒ `LAdvanceCommitIndex(nci = mci)`：`log[mci-1].term == term` 即 `maybe_commit` 的检查；`replicator_count >= quorum`：raft-rs 计数含 self（`matched = persisted`），spec 无条件计 self，spec 计数 ≥ raft-rs 计数 |
| 之后 `bcast_append` / `send_append` / `send_append_aggressively` | 0..k 条 `MsgAppend` | 每条 ⇒ `LSendAppendEntries` |
| `lead_transferee` | 门外 | — |

**`handle_heartbeat_response`**：`(update_committed, recent_active, resume, ins)`；`matched < last`
时 `send_append` ⇒ `LSendAppendEntries`，否则 stutter；ReadIndex 分支门外。

**`on_persist_entries`（宿主回调，Tick 组）**：`(persisted := index)`；Leader 时 `(self.matched)`
（V2 丢 self），`maybe_commit` ⇒ `LAdvanceCommitIndex`，`bcast_append` ⇒ N 段 `LSendAppendEntries`。
Follower 时无标记写入，stutter。

### 3.4 复制：follower 侧

**`step_follower` 的 `MsgAppend`** → `(election_elapsed, leader_id)` → `handle_append_entries`：

| 情形 | 效果 | 归属 |
|---|---|---|
| `m.index < committed` | `→ MsgAppendResponse{index: committed, commit}` | ⇒ `LFollowerStaleAppend(prev = m.index)` |
| `maybe_append` 返回 `Some(_, last)` | `[log := 按 maybe_append 的函数式 ensures]`：conflict = 0 → 不变（H1 重复投递）；conflict = prev+1 → `take(prev).push(e)`（H2，`conflict > committed` 否则 fatal）；无条目 → 不变；`[committed := max(old, min(m.commit, last))]`；`→ MsgAppendResponse{index: last}` | ⇒ `LFollowerAppendEntries`：`ae_log_after`、`ae_commit_after` 与 ensures 逐项对应；`prev_log_ok` = `match_term` 成立；`truncate_ok` = conflict 检查 **A7-2**：`last == 0`（prev 0 的空 AE）时应答 index 0 读作 0 拒绝，闭 `LRejectAppendEntries`（第四守卫 `prev == 0 ∧ !has_entry`，`s_ == s`：commit_to(min(commit, 0)) 与空追加都不动状态） |
| `maybe_append` 返回 `None` | `→ MsgAppendResponse{index: m.index, reject, reject_hint, log_term}` | ⇒ `LRejectAppendEntries`：`!prev_log_ok` = `match_term` 失败（见 **B10** 的 `term(idx > last) == 0` 边角） |
| `hint_term.is_none()` 的 fatal | abort | 不是闭合义务（受信 abort），A3 可选证不可达 |

前奏若已 `LStepDown`，本组为两段。

**`step_follower` 的 `MsgHeartbeat`** → `handle_heartbeat`：`commit_to(m.commit)` →
`[committed := max(old, m.commit)]`（`m.commit > last` 时 fatal；`heartbeat_commit_ok` 的发送侧约束
保证可达路径上 `m.commit <= matched <= last`，fatal 路径是受信 abort）；`→ MsgHeartbeatResponse{commit}`
⇒ `LFollowerHeartbeat`：`heartbeat_commit_after` 在非 fatal 路径上等于 `commit_to` 的结果。

### 3.5 宿主循环与初始化

- `RawNode::ready` / `advance*`：`stable_entries` / `stable_snap` 只搬 unstable 到 store，
  `log_view` 不变（A3 α 的函数式 ensures 已证）；`msgs` 被取走（发射耦合的消费端）；无标记写入。
- `commit_apply`：`(applied)`；`auto_leave` 门外。
- `Raft::new` / `RawNode::new`：空 Storage 上 `term = 0, vote = 0, log = ∅, committed = 0`，
  progress 由 `confchange::restore` 建立（`next = last+1`，未标记）→ `LInit`。非空 Storage
  （重启）不是 `LInit`：Restart 不建模（roadmap §3），证书只覆盖新起节点。

## 4. 17 个动作的落点总表

| 动作 | raft-rs 落点 | 触发 |
|---|---|---|
| `LTimeout` | `tick_election` → `hup` → `campaign_kind` | Tick |
| `LStepDown` | `step` 前奏 `become_follower(m.term > term)` | Recv（任意建模消息） |
| `LGrantVote` / `LRejectVote` | `step` 的 RequestVote 分支 | Recv(RequestVote) |
| `LReceiveVoteGranted` / `LBecomeLeader` / `LStepAside` | `poll` 的三种结果（Lost 是 `LStepAside`，2026-09-25 前叫 `LLoseElection`）；`step_candidate` 收同任期 Append/Heartbeat 也先闭 `LStepAside`；`become_pre_candidate` 从 Candidate 来时同 | Recv(VoteResponse / AppendEntries) / Tick |
| `LStepAside`（leader 一侧，2026-09-25 前叫 `LAbdicate`） | `step_leader` 的 `MsgCheckQuorum`：`check_quorum_active` 为假时 `become_follower(term, INVALID)` | Tick（MsgCheckQuorum 是本地消息） |
| `LClientRequest` | `append_entry`：`become_leader` 的空条目、`MsgPropose` | Recv(VoteResponse) 组内 / Tick |
| `LSendAppendEntries` | `maybe_send_append`、`send_heartbeat`（**A8**：带 context 的心跳闭 `read_ctx` 不为 0 的这个动作，2026-09-25 前另闭 `LSendReadProbe`） | Tick / Recv 组内均可（H6） |
| `LHandleAppendResponse` / `LHandleAppendReject` | `handle_append_response` | Recv(AppendResponse) |
| `LAdvanceCommitIndex` | `maybe_commit`（响应路径、`on_persist_entries`） | Recv / Tick |
| `LFollowerAppendEntries` / `LFollowerStaleAppend` / `LRejectAppendEntries` | `handle_append_entries` 三条路径 | Recv(AppendEntries) |
| `LFollowerHeartbeat` | `handle_heartbeat`（**A8**：应答带回心跳的 `read_ctx`；2026-09-25 前回声另记一段闭 `LReadAck`，两段都在 wire push 之前，`lemma_wire_ok_send2`） | Recv(AppendEntries 心跳视图) |
| `LLearnCommit`（2026-09-24 前叫 `LCommitByVote`） | `maybe_commit_by_vote`（拒票路径、投票响应路径）：重开一个 Recv 组接收消息的 `CommitInfo` 分量 | Recv(CommitInfo) |
| `LShareCommit`（2026-09-24 起，取代 A7-2 的 `LPreVote` / `LGrantPreVote` / `LRejectPreVote`） | `campaign_kind`（投票 / pre-vote 请求的 commit 位置，`share_commit_seg`）；`step` 投票分支里回复的第 1 分量（发 wire 消息前先记）；`step` 的 PreVote 拒绝分支（含 `<` 前奏的空分享） | Tick / Recv 组内均可（自发，广播） |
| `LReadRequest`（A8） | `step_leader` 的 `MsgReadIndex` 臂，拆成 `step_leader_read_index`（`step_leader` 本身已到 rlimit）：`commit_to_current_term` 守卫 → `add_request` 入队（2026-09-25 起单节点也先入队，`[port, T3]`），然后单节点走 `settle_reads`（自己的 ack 就是 quorum：`LReadAnswer`），多节点发带 context 的心跳广播 | Tick（`MsgReadIndex` 是本地 / 转发消息） |
| `LReadRecvAck`（A8） | `handle_heartbeat_response` 的读尾巴，拆成 `handle_read_ack`（同样为 rlimit）：`recv_ack`（`[pending_reads]`）就闭合；ctx 不再挂起则回滚 | Recv(AppendResponse，`read_ctx` 不为 0)：应答本身先按 stutter 回滚一次，读尾巴再开一个 Recv 组（2026-09-25 前开在应答的第 1 分量 `ReadAck` 上） |
| `LReadAnswer`（2026-09-25 起，从 `LReadRequest` / `LReadRecvAck` 里拆出来的一般动作） | `answer_reads`（三处共用的 `advance` 循环，`[port, T3]`）：`has_quorum` 为真后 `advance`（`[pending_reads] [served_ctxs]`）→ 逐条 `→ MsgReadIndexResp`。调用处：`handle_read_ack`（回声凑齐 quorum）、`settle_reads`（单节点刚入队的读；`post_conf_change` 的重判：leader 给自己再 ack 一次是空操作——`reads_ok` 保证自己的 ack 早已在内——再按新配置 `has_quorum`） | 自发；Tick / Recv 组内均可（答复按消息里的 origin 路由） |
| `LLearnCommit`（A8 来源） | `step_follower` 的 `MsgReadIndexResp`：`read_states.push`（宿主输出，不建模）+ `maybe_commit(index, term)` | Recv(ReadIndexResp) |

## 5. 阻塞与待办

| # | 类型 | 内容 | 处理 |
|---|---|---|---|
| **B1** | spec 放宽 | raft-rs 的 `can_vote` 多一个条件：`vote == INVALID` 时还要求 `leader_id == INVALID`（本任期已知 leader 则拒票，etcd 的防扰动规则）。场景：F 先收 leader Y 的 `MsgAppend(T)`（`vote` 清零、`leader_id = Y`），再收候选人 X 的 `RequestVote(T)`，X 日志够新 → raft-rs 拒绝，但 `LRejectVote` 的三个理由（任期过期 / 已投他人 / 日志不够新）都不成立，也不能闭合 `LGrantVote` | 把 `LRejectVote` 的 guard 放宽为 `true`：拒票永远安全（只减少授出的票，效果不改状态，发的响应无人计数），安全证明不依赖拒票理由。raft.tla 的三条理由降为注释。**需改 spec + 复验** |
| B2 | 视图 | `LBecomeLeader` 保留 `votes_granted`，raft-rs `reset` 清空 | V1 角色冻结视图，不改 spec |
| B3 | 视图 | `LStepDown` 保留 `match_index`，raft-rs `reset` 清零 | V2 leader 冻结视图，不改 spec |
| **B4** | 边界条件 | `LHandleAppendResponse` 要求 `new_match <= log.len()`，raft-rs 不检查（错值会在之后 `commit_to` fatal） | 加进 `step_pre(m)`：`MsgAppendResponse ∧ !reject ⟹ m.index <= raft_log.last_index()`，宿主在网络边界丢弃违例消息（与现有 `m.index < u64::MAX` 同类） |
| B5 | 已退役 | `LSendAppendEntriesAdvance` 在 V3 下无人闭合；标本也不用 | 同日删除（18 → 17 分支） |
| ~~B6~~ | 已退役（A7-5） | spec 单条载荷；raft-rs 一条 `MsgAppend` 带多条 entries | BR1 捆包视图 + BR2 ghost 分解（§2.2）：`step_pre` 只留 `append_msg_wf`（连续、索引空间内、任期 > 0），条数不限 |
| B7 | 受信 abort（**A5 已撤销**） | `handle_heartbeat` 的 `commit_to(m.commit > last)`、`handle_append_entries` 的 `hint_term.is_none()`、`maybe_append` 的 `conflict <= committed` 三处 fatal | 不是闭合义务；A3 只闭合非 fatal 路径。`abort` 改 `requires false` 后三处分别成为 B22、已证不可达、已证不可达（账见 `port-audit.md` §6） |
| B8 | 不变量 | `LHandleAppendReject` 要 `new_next ∈ [1, len+1]` | V3 影子取 `clamp(next_idx, 1, len+1)`，不需要 `matched <= last` 的 port 不变量 |
| **B9** | 边界条件 | 同 B6 的另一面：`LFollowerAppendEntries` 的 `ae_prev_index >= 0` 等由 u64 自动满足；`append_msg_wf` 已在 `step_pre` | 已有 |
| B10 | 边角 | raft-rs `term(idx > last) == Ok(0)`：`prev > last ∧ log_term == 0` 时 `match_term` 为真，随后 `truncate_and_append` 越界 fatal。spec `prev_log_ok` 要求 `prev <= len`。门内 leader 的 `log_term = term(prev)`，`prev > 0` 时条目任期 ≥ 1，不会发 0 | `step_pre`：`MsgAppend ∧ m.index > 0 ⟹ m.log_term > 0`；同时 port 不变量"日志条目任期 ≥ 1" |
| B11 | 组合点 | `tick_election` 里 `step(MsgHup)`、`tick_heartbeat` 里 `step(MsgBeat)`、`poll` 里 `become_leader` + `bcast_append`、`handle_append_response` 里 `send_append*`：一组多段、嵌套调用 | 按"预期连续段"纪律：组在 `step` / `tick` / `propose` / `on_persist_entries` / `advance` 入口开，出口 `fully_closed`；内部调用只闭段不开组 |
| B12 | 边界条件（A3 施工中发现） | raft-rs 把 `term == 0` 当本地消息，跳过任期检查；spec 对 term 0 的 AppendEntries 走 stale/reject | `step_pre`：六种建模类型 ⟹ `m.term > 0`；反向：MsgHup / MsgBeat / MsgUnreachable / MsgPropose ⟹ `m.term == 0`（raft-rs 自己的约定：`send` 不给 Propose 附任期） |
| B13 | 边界条件 | 自己发给自己的消息：候选人收到 `from == id` 的 RequestVote 会因 `vote == from` 授票，spec 的 grant 要求 Follower；`from == 0` 会让 `vote = 0` 与 `has_voted = true` 冲突 | `step_pre`：建模类型 ⟹ `m.from != id ∧ m.from != 0` |
| B14 | 边界条件 | `MsgAppendResponse.request_snapshot != 0` 会把 progress 推进快照请求态（门外） | `step_pre`：`MsgAppendResponse ⟹ request_snapshot == INVALID_INDEX`；`gate` 不变量：每个 progress 无快照请求、`pending_snapshot == 0`、状态非 Snapshot |
| B15 | 边界条件 | spec 的 LClientRequest 一次一条；`RawNode::propose` 只造一条 EntryNormal | `step_pre`：`MsgPropose ⟹ entries.len() == 1 ∧ EntryNormal ∧ term == 0` |
| B16 | 边角 | raft-rs `find_conflict` 把"末尾之外、term 0"的条目当已存在（`term(idx > last) == 0` 匹配），spec 会追加它 | `append_msg_wf`：每条 entry `term > 0`（leader 的条目任期恒 ≥ 1）；与 B10 对偶：`index == 0 ⟹ log_term == 0` |
| B17 | 视图 | 拒绝响应的 `index` 是被拒的 prev 位置（回退提示），spec 的 reject 响应 `match_index = 0` | `msg_view`：`reject ⟹ match_index = 0`（视图选择，不改 spec） |
| B18 | 标签放宽 | 单节点集群在 Tick 组里直接当选（`campaign` → `poll` → Won），`BecomeLeader` 原来只绑 VoteResponse 触发 | `label_compatible`：`BecomeLeader` / `LoseElection` 对任意触发成立（无参数动作，放宽只削弱 wf，不动 refinement） |
| B19 | 组合点 | 候选人在本任期收到 leader 的 Append/Heartbeat：raft-rs `become_follower` 清空计票，spec 的 follower accept 保留 `votes_granted` | 先闭 `LLoseElection`（同任期、清票、无守卫），再作为 Follower 闭 accept；两段同一 Recv 触发 |
| B20 | 边界条件（A4） | 组合定理按发送方的 rank 索引网络包，非 voter 的 `from` 无 rank | `step_pre`：六种建模类型 ⟹ `progress ∋ m.from`（原先只对三种响应要求）；`valid_incoming` 同步 |
| B22 | 边界条件（A5） | 心跳 `commit > last_index` 时 `commit_to` abort；正确 leader 发 `min(matched, committed)`，畸形消息才触发 | `step_pre`：`MsgHeartbeat ⟹ m.commit <= last`；`valid_incoming` 同步 |
| B23 | 宿主契约（A5） | `become_leader` 断言 `last_index == persisted`（上游注释：投票消息在持久化之后才发，候选人期间日志不变；单节点直接当选） | `step_pre`：Candidate 收 VoteResponse ⟹ `persisted == last`；单 voter 收 MsgHup/MsgTimeoutNow ⟹ 同上（`singleton_persisted`）；`RawNode::tick`/`campaign` 同；`valid_incoming` 判定 |
| B24 | 边界条件（A7-2） | raft-rs 同意 pre-vote 时用默认消息回应，commit 字段为 0/0。2026-09-24 起同意回复不建模（零分量消息），这条保证它确实不带 commit 位置可采纳。PreCandidate 靠这条应答赢时立刻开真选举（要 headroom；单 voter 要 B23 的持久化） | `step_pre`：`MsgRequestPreVoteResponse ∧ !reject ⟹ commit == 0 ∧ commit_term == 0`；`PreCandidate 收 PreVoteResponse ⟹ headroom ∧ singleton_persisted`；`valid_incoming` 判定 |
| B25 | 宿主契约（A7-2，**验证器标出**） | raft-rs #511：任期 0 的节点拒绝 pre-vote（对方日志不新，或等长而优先级低）时应答带 term 0，`send()` 的"term should be set"断言触发。`abort` 带 `requires false` 后成为 `step` 入口的义务 | `step_pre`：`MsgRequestPreVote ∧ term == 0 ⟹ !prevote_refused_at_term0(m)`（拒绝条件按 `is_up_to_date` 与 `get_priority` 逐字写成 spec）；`valid_incoming` 判定并丢弃；`findings.md` Finding 3 |
| B26 | 边界条件（A7-2，**验证器标出**，spec 层） | raft-rs 在拒绝 PreVote 的路径上也跑 `maybe_commit_by_vote`，而 PreVote 不改任期：节点可按高任期候选人的 commit 位置提交。spec 的 `LLearnCommit`（原 `LCommitByVote`）有 `info_term <= current_term`，安全证明的 commit 见证 `ServerCommitPrefix` 依赖它：从更高任期继承的 commit 不必在中间任期 leader 的日志里，H4 的 stale-append 捷径（prev < commit ⟹ 答 match = commit）此时会声称对方日志不满足的 match，`ResponsesAgree` 破 | 不放宽 spec（去掉守卫的证明工作单列在 roadmap.md）；`step_pre`：`MsgRequestPreVote ∧ m.term > term + 1 ⟹ !would_commit_by_vote(m)`（请求视图的任期是 `m.term − 1`，所以 2026-09-24 起只挡"高 2 以上"的；会被采纳的 commit 位置才挡），`valid_incoming` 判定并丢弃；`findings.md` Finding 4 |
| B27 | API 契约（A7-3） | `assign_commit_groups` 对每对 `(peer, group)` 断言 `group > 0`（上游文档："`group_id` should be larger than 0"） | requires：`forall i. ids[i].1 > 0`；宿主按文档调用。`commit_group_id` 不进任何视图，赋值保 `inv`（`lemma_inv_after_group_change`） |
| B28 | 边界条件（A7-4） | `MsgTimeoutNow` / `MsgTransferLeader` 带任期但不建模；任期高于本节点时前奏会 `become_follower`，而模型的 LStepDown 绑定在收到的建模包上 | `step_pre`：两种类型 ⟹ `m.term <= term`（leader 的 TimeoutNow 到达已 match 其日志的 follower，转发的 TransferLeader 到达它指名的 leader：正确运行下恒成立）；`valid_incoming` 判定并丢弃 |
| B29 | 边界条件（A7-4，**验证器标出**） | follower 转发 `MsgTransferLeader` 时 `send` 给它附任期；若这条消息到达另一个认得 leader 的 follower，会被再次转发，`send` 的 "term should not be set" 断言触发 | `step_pre`：`MsgTransferLeader ∧ term ≠ 0 ∧ term == 本任期 ∧ Follower ⟹ leader_id == INVALID`（它只到达指名的 leader，或任期已过的节点）；`valid_incoming` 判定并丢弃；`findings.md` 非缺陷表 |
| B31 | 调用方前置（A8） | 同一 leader 任期内重复使用 context：raft-rs 用 context 匹配回声，答完后再次请求同一 context 会把滞留的旧回声算进新一轮（读索引可能落后于请求时的提交长度）；上游文档把 context 唯一性写成调用方义务 | spec 守卫 `!pending ∧ !served`；端口 `step_pre` 的 ghost 行 `read_ctx_fresh`，`valid_incoming` 判定不了，作为 `step_checked` / `RawNode::read_index` 的 `requires` 交给调用方；`findings.md` 非缺陷表 |
| B32 | 边界条件（A8） | 空 context 的读请求：raft-rs 永远不会答复它（心跳把空 context 当"无"，`handle_heartbeat_response` 对空 context 直接返回），且视图以 context 非空区分带不带读（空 context 的 `read_ctx` 是 0，即"不带"） | `step_pre`：`MsgReadIndex ⟹ entries[0].data 非空 ∧ term == 0 ∧ (from == INVALID ∨ from 是 voter)`；`valid_incoming` 判定并丢弃 |
| B33 | 配置门（A8，已有） | `ReadOnlyOption::LeaseBased` 靠时钟，永久出界 | `config_in_gate_spec` 的 `read_only_option == Safe`（`reads_ok` 里也带着，`step_leader` 的 LeaseBased 分支证为不可达） |
| B34 | 调用方契约（A9） | 配置提案指名的节点属于初始配置（universe）：rank 空间是静态全集，universe 外的 id 没有 rank | `Raft::propose_in_universe(m)`，`step` / `step_checked` 的 requires；形状（一个 AddNode / RemoveNode、非 0 节点）由 `valid_incoming` 判定 |
| B35 | 这一刀门外（A9） | leader 移除自己（`gate_base` 要 `voters ∋ id`）；移除最后一个 voter（raft-rs 拒绝）。~~apply 时 leader 有待答的读~~——2026-09-25 起进门：`LReadAnswer` 按当前配置判 quorum，`post_conf_change` 的重判就是它（`settle_reads` 已验证） | `Raft::apply_pre(cc)`：`RawNode::apply_conf_change_v2` 的 requires |
| B30 | 配置门（A7-5） | `batch_append` 的 `try_batching` 可把新 entries 并入队列里一条空追加，得到 `entries` 起点低于 `index + 1` 的 MsgAppend（上游见证 `batch_append_merges_into_empty_append_at_a_different_prev`）；上游无害，但 spec 无此形状的包 | `batch_append = false` 留门外（`gate_base` 的 `!batch_append`、`send_pre`）；纳入需要"载荷不超过 prev 的追加读作空追加"的视图规则与 follower 侧的等价证明，见 `port-audit.md` §6.5 |

## 6. 落地形态（A3 完成，2026-09-08）

- 端口自有文件 `coupling.rs`：`Raft` 的 ghost 字段 `log / c / votes_g / match_g / next_g`（编译期擦除）；
  视图 `msg_view`（§2.1）、`state_view`（§1 的 α，`has_voted = vote != 0`）、`votes_view`（V1）/
  `match_view`（V2）；`coupled() = replay(log) == state_view`；ghost 操作 `open_recv / open_tick /
  ghost_set / ghost_send / close_seg` 只加不改。`gate` 是配置门的状态化（uncompacted、无快照请求、
  无 transfer、无 joint / learner、`progress.dom() == voters`、`votes.dom() ⊆ voters`、A5 加 `store.synchronous()`）。
- 段纪律：`step` 对 wire 消息开 Recv 组（`open_recv_if`），本地消息（term 0）不开组；高任期先闭
  LStepDown；处理器在同一 Recv 触发下闭自己的动作；什么都没做的组由 `settle` 回滚开组项。自发动作
  （LTimeout、LClientRequest、LAdvanceCommitIndex、LSendAppendEntries）各自开 Tick 组。
- 发送：`RaftCore` 的发送函数给出函数式 ensures（`append_send_ok / heartbeat_send_ok`），`Raft` 层
  包装在调用后用 `ghost_emit` 把新入队的每条消息记成一段——E1 的实现；RequestVote 广播是同一语义
  Send 的 N−1 份拷贝。
- `poll` 带 ghost 参数 `campaign`：自投票段闭 LTimeout，peer 的授票闭 LReceiveVoteGranted；Won 走
  `become_leader`（闭 LBecomeLeader，再经 `append_entry` 闭 LClientRequest）后 `bcast_append`；Lost 闭
  LLoseElection。LAdvanceCommitIndex 的多数派守卫：`committed_index` 的 ensures 给出见证集 `w`（排序
  shim 的置换见证 + 无重复枚举），`lemma_replicator_count` 把它映射到 spec 的 `replicator_count`。
- `step` 带 `#[verifier::rlimit(120)]`（分发器一个函数体承载全部分支；投票分支的证明抽成
  `lemma_grant_vote / lemma_reject_vote`）。三个门外 API（`report_snapshot / transfer_leader / read_index`）
  标 `requires outside_gate()`（= false）。
- A4 在此之上把索引空间换成 rank、Entry 带路由、`routed` 进 `inv_core`，见 `composition.md`。

## 7. 使用约定：证明对谁成立（2026-09-24 重写）

这一节写给要使用或审查 port 版代码（我们移植并验证的那份 raft-rs）的人。它回答一个问题：
**调用方满足哪些条件，下面的保证才成立。** 条件分四块：怎么调用、怎么配置、调用方自己要保证的事、
证明不覆盖的范围。最后列出没有经过验证、只能信任的部分。

代码是准绳：消息条件在 `raft.rs` 的 `step_pre`（运行时检查在 `valid_incoming`），配置条件在
`raw_node.rs` 的 `config_in_gate_spec`，状态条件在 `coupling.rs` 的 `gate_base` / `gate_role`，
调用方契约是各入口函数的 `requires`。每条限制的来由在 §5 的 B 编号表里。

### 7.1 保证什么

每个节点都满足下面四块条件时：

- 每个节点实际执行的每一步，都对应 spec（`src/protocol/Raft/`）里允许的一步（refinement，
  机器检查）；
- 多个节点合起来满足 Raft 的安全性：一个 term 最多一个 leader、日志匹配、已提交的日志不会丢或被改、
  读请求线性一致（组合定理，`composition.md`）；
- 已验证的代码里每一个 `panic!` / `assert!` / `unwrap()` / `fatal!` 都证明了走不到。

不保证 liveness：证明只说"不会做错的事"，不说"该做的事终究会做"（比如 leader 一定会选出来）。

### 7.2 怎么调用：用做了运行时检查的入口

| 用这个 | 不用这个 | 它替你检查了什么；不满足时 |
|---|---|---|
| `RawNode::new_gated` | `RawNode::new` | 配置在 7.3 的范围内，存储是空的（不支持从已有数据重启）；否则返回 `ConfigOutsideGate` / `StoreNotEmpty` |
| `RawNode::step_checked` | `RawNode::step` | 消息满足 `step_pre`：快照类消息、格式不对的消息、会让 raft-rs 崩溃或走到证明外的消息（B4、B10、B12、B13、B20、B22、B25、B26、B28、B29、B32 等）一律拒收，返回 `StepOutsideGate` / `StepInvalid`。被拒的消息在 spec 里等同于网络丢包 |
| `RawNode::advance_checked` | `RawNode::advance` | 交回来的 Ready 就是最后拿走的那个，存储的日志末尾和 Ready 记录一致；否则返回 `PersistContractViolated` |
| `RawNode::apply_conf_change_v2` | `RawNode::apply_conf_change` | 不做检查，只是验证过的版本；条件见 7.4 |

其他入口（`tick`、`campaign`、`propose`、`read_index`、`ready`、`advance_apply(_to)`、`transfer_leader`、
`report_unreachable`、`set_priority`、`ping`、`skip_bcast_commit`，以及 `Raft` 上的流控接口
`adjust_max_inflight_msgs` / `maybe_free_inflight_buffers`）是验证过的，按 7.4 使用即可。标了 `outside_gate`
的入口（`on_entries_fetched`、`request_snapshot`、`report_snapshot`、`set_batch_append`）不在证明范围内，
不要调用。

几个入口的前置条件里有 `headroom` 一类的条件：term 和日志下标离 2^64 还有余量。实际运行中恒成立，
不需要调用方操心。

### 7.3 怎么配置

`new_gated` 会检查下面这些，不满足就拒绝构造：

| 配置 | 要求 | 原因 |
|---|---|---|
| `id` | 非 0 | raft-rs 用 0 表示"没有节点" |
| `read_only_option` | `Safe` | `LeaseBased` 依赖时钟，永久不在范围内（B33） |
| `batch_append` | `false` | 合并后的消息形状 spec 里没有（B30） |
| `applied` | 0 | 只支持从空存储启动 |
| `max_inflight_msgs` | ≤ `usize::MAX / 2` | 下标运算不溢出 |

初始成员配置：只有 voter，没有 learner，不是 joint 状态，没有 `auto_leave`；本节点在里面；不含节点 0。
初始成员集合同时就是"全集"：以后的成员变更只能在这个集合里加减节点（B34）。

其余配置（`pre_vote`、`check_quorum`、`priority`、`max_size_per_msg`、`max_inflight_msgs`、
`disable_proposal_forwarding`、`skip_bcast_commit`、group commit 等）任意取值都在范围内。

### 7.4 调用方自己要保证的事

下面这些 port 版代码判断不了，只能由调用方保证；它们都是 raft-rs 自己的使用要求，我们只是写成了
前置条件。

1. **处理 Ready 的顺序（B23）。** 拿到 Ready 后，先把 hard state 和新日志写进存储，再发消息，再调
   `advance`。raft-rs 的 leader 当选时断言日志已经持久化，就是靠这个顺序。
2. **存储要可靠。** 写进去的日志读出来一模一样（`persist_storage_ok`），读取已有范围时同步返回、
   不报"暂时不可用"（`synchronous`）。这是信任的部分，见 7.6。
3. **按顺序应用配置变更（A9）。** 已提交的日志里遇到配置条目，要在 `advance` 之前、按日志顺序调用
   `apply_conf_change_v2` 应用它（`apply_ok`）。
4. **能应用的配置变更（A9，B35）。** 一次只加或减一个 voter，节点属于初始集合；不能是 leader 删除它
   自己（raft-rs 会在下一次持久化时崩溃，findings.md 第 5 条；TiKV 的做法是应用后立刻让 leader
   下台）；不能删掉最后一个 voter；leader 应用时手上不能有没答完的读请求。
5. **配置变更提案（B34）。** `propose_conf_change` 提议的节点必须属于初始集合。
6. **读请求的 context（B31、B32）。** 非空，而且同一个 leader 任期内不重复（raft-rs 文档自己的要求）。
7. **`advance_apply_to(idx)` 的范围。** `applied ≤ idx ≤` 已经交给你的最后一条已提交日志。
8. **`assign_commit_groups` 的 group id 大于 0（B27）**，上游文档的要求。
9. **不压缩、不替换存储里的日志。** 不调用存储的 `compact`、`apply_snapshot`，也不通过 `mut_store` /
   `mut_prs` 直接改内部状态。证明要求日志从第 1 条起完整保留（`uncompacted`），这一条 port 版代码在运行时
   不检查。

### 7.5 证明不覆盖的范围

| 范围外 | 原因 | 计划 |
|---|---|---|
| 快照、日志压缩、`request_snapshot` | 还没建模 | A10 |
| 从已有数据重启 | 还没建模 | 未排期 |
| joint consensus、learner | 还没建模 | A9-2 |
| leader 删除自己、删除最后一个 voter | raft-rs 在前一种情况下会崩溃；后一种 raft-rs 自己拒绝 | 需要改 raft-rs，按"不改 raft-rs"的原则暂不做 |
| 成员变更时 leader 有没答完的读请求 | spec 还缺"变更后重新判断读请求多数派"这个动作 | A9-1 收尾 |
| term 比本节点高 2 以上、带的 commit 位置能推进本节点的 pre-vote | spec 比需要的严，在入口丢掉（B26，2026-09-24 收窄一格） | 去掉 `LLearnCommit` 任期守卫的证明工作单列（roadmap.md） |
| term 为 0 的节点会拒绝的 pre-vote | raft-rs 在这里会崩溃（#511），在入口丢掉（B25） | 需要改 raft-rs |
| 基于时钟的读、`batch_append`、异步读取日志 | 未建模 | LeaseBased 永久不做，异步读取日志随 A10，`batch_append` 未排期 |
| liveness | 方法本身只证安全性 | 不做 |

### 7.6 信任的部分（没有经过验证）

- **存储的实现**（TiKV 里是 RocksDB 上的 `PeerStorage`）：只按 `Storage` trait 的契约使用。
- **配置变更的编解码**：port 版代码自己写的定长格式，`parse_conf_change_v1/v2` 按契约使用。
- **`Changer::simple` 的变更运算**：以受信契约 `simple_gated` 使用，函数体没有验证。
- **`Raft::new` 的构造**：受信契约，空存储启动时它给出的初始状态已由 `new_gated` 核对。
- **protobuf 访问器、哈希表键等底层包装**（`eraftpb.rs`、`shims.rs` 里的 `external_body`）：每个只做
  一次字段读写或容器操作。
- **两处容量 `debug_assert`**（`inflights.rs`），只在 debug 构建生效。

其余代码全部经过 Verus 检查。标了 `external_body` 的其他函数都在 7.5 的范围之外，分两种：一种前置条件是
`requires false` 或 `outside_gate`，已验证的代码根本调不了（joint 的两条路径、成员变更后的读请求收尾、
上面列为"不要调用"的 RawNode 入口）；另一种契约只保证 `wf`，不保证证明需要的不变量（快照的收发与应用、
`request_snapshot`、直接改内部状态的 `mut_prs` / `mut_store`），已验证的代码一旦调用就证不回不变量，所以验证器逼着我们证明这些调用点
在范围内走不到；调用方直接调用它们，就离开了证明范围。

*沿革：2026-09-08 定下"能挪进验证区的都挪"，由此有了 `step_checked` / `new_gated` / `advance_checked`
三个带检查的入口（A3）；A5 把所有 abort 变成证明义务；A8、A9 各加了调用方契约（7.4 第 3–6 条）。*
