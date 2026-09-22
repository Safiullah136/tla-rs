# raft-rs 闭合性预审（A3 施工图）

> 2026-09-08。对象：`src/ports/raftrs/` 在首投配置门（`raftrs-port-audit.md` §3.3）
> 下可达的核心路径；目标：`src/protocol/Raft/raft.rs` 的 17 个动作，
> `raft_refinement.rs::LNextAtomic`（17 分支）。判据沿用 `spec-raft-tla-alignment.md` §4 的
> 闭合性透镜：**每一次标记字段写入、每一次 `msgs` 入队，都要有一个归属动作**；
> 没有归属的写入是硬阻塞，没有归属的发送是硬阻塞，只有未标记字段写入的段是 stutter
> （回滚开组）。本清单是 A3 插桩的施工图：§3 的每一行就是一个 `Set`/`Close` 落点。

## 0. 结论摘要

- 核心路径 **全部可闭合**，条件是下面 §1 的三条视图约定、§2 的一条发射规则、
  §5 的一处 spec 放宽（B1）和三条网络边界有效性条件（B4/B9/B10）。
- 17 个动作全部有 raft-rs 落点。原第 18 个 `LSendAppendEntriesAdvance` 在 next_index
  影子方案下无人闭合（§5 B5），已于同日退役。
- 没有发现"效果值不等"的账面阻塞；A0.5 那五条已经落地，第三轮硬化把 follower
  侧的三种接受都对上了。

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
| `MsgRequestVote{term, from, index, log_term, commit, commit_term}` | `RequestVote{term, candidate: from, last_log_index: index, last_log_term: log_term, commit, commit_term}` | `campaign_kind` 构造 |
| `MsgRequestVoteResponse{term, from, reject, commit, commit_term}` | `VoteResponse{term, granted: !reject, voter: from, commit, commit_term}` | 同意路径 commit 字段为默认 0，与 `LGrantVote` 一致 |
| `MsgAppend{term, from, index, log_term, entries, commit}` | `AppendEntries{term, leader: from, prev_index: index, prev_term: log_term, entry_term: entries[0].term ∣ 0, value: value_view(entries[0].data) ∣ 0, has_entry: len == 1, leader_commit: commit}` | 配置门 `max_size_per_msg = 0` 使 `entries()` 至多返回一条（`limit_size` 首条必留） |
| `MsgHeartbeat{term, from, commit}` | `AppendEntries{term, leader: from, prev_index: 0, prev_term: 0, entry_term: 0, value: 0, has_entry: false, leader_commit: commit}` | 心跳视图；`context` 门外恒空 |
| `MsgAppendResponse{term, from, index, reject, reject_hint, log_term, commit}` | `AppendResponse{term, success: !reject, match_index: if reject { 0 } else { index }, follower: from}` | 拒绝时 `index`（= 请求的 prev）、`reject_hint`、`log_term` 合法遗忘；`commit` 合法遗忘 |
| `MsgHeartbeatResponse{term, from, commit}` | `AppendResponse{term, success: true, match_index: 0, follower: from}` | 与 `LFollowerHeartbeat` 的应答一致 |
| `MsgHup` / `MsgBeat` / `MsgPropose`（本地） | 开组触发 `Tick` | 不是网络消息，不进视图 |
| `MsgSnapshot`、`MsgSnapStatus`、`MsgUnreachable`、`MsgTransferLeader`、`MsgTimeoutNow`、`MsgReadIndex(Resp)`、`MsgRequestPreVote(Resp)`、`MsgCheckQuorum` | 无 | 门外，宿主不发；`step_pre` 可直接排除 |

`send()` 给非投票类消息补 `m.term = self.term`，所以每条 AppendEntries / 响应的 `term`
都是发送时的当前任期，与 spec 消息的 `term` 字段一致。

### 2.2 发射规则 E1（广播 N ↦ 1）

`campaign_kind` 给每个 voter 发一条内容相同的 `MsgRequestVote`，spec 的 `LTimeout`
只发一条 `RequestVote`（spec 消息无 `to`，分布式模型里同一条语义消息可投递到任意 dst）。
`bcast_heartbeat` / `bcast_append` 给每个 follower 发的消息各不相同（commit、prev 不同），
一条对应一个 `LSendAppendEntries` 段。统一的发射耦合：

> 一个段内入队 `msgs` 的每条 wire 消息，其视图等于该段某个语义 `Send`；
> 语义 `Send` 可以有 0 到 N 条 wire 副本（单节点集群的 `LTimeout` 有 0 条）。

安全证明的网络模型只要求网络里的包来自 `sent_packets`（子集 + 路由），少副本合法。

## 3. 逐路径清点

记号：`[X]` = 标记字段写入（`Set`），`(x)` = 未标记写入，`→ M` = 入队，`⇒ A` = 段闭合到动作 A。
每个 handler 是一个组；组内可有多段；无 `Set`、无 `Send` 的组回滚（stutter）。

### 3.1 `step` 前奏（所有网络消息）

| 分支 | 效果 | 归属 |
|---|---|---|
| `m.term > self.term` | `become_follower(m.term, ·)`：`reset` → `[term := m.term] [vote := 0] (timers, leader_id, ...) [votes := ∅]`（V1：Follower 视图 ∅）`(每个 progress reset)`（V2：离开 Leader 冻结；非 Leader 视图不动）；`[state := Follower]` | ⇒ `LStepDown(new_term = m.term)` |
| `m.term < self.term` | 门内（`check_quorum = pre_vote = false`）不回应，直接 return | stutter（spec 允许 `LRejectVote`/`LRejectAppendEntries` 的过期任期分支，raft-rs 选择不发） |
| `m.term == self.term` | 无 | — |

### 3.2 选举

**`tick_election`（Tick）**：`(election_elapsed++)`；到期且 `promotable` → `(election_elapsed := 0)` → `hup` → `campaign_kind(Election)`：

| 步骤 | 效果 | 归属 |
|---|---|---|
| `become_candidate` | `reset(term+1)`：`[term += 1] [vote := 0]`（随后）`[vote := self]` `[votes := ∅]` `(progress reset)`；`[state := Candidate]` | 与下一行合为一段 |
| `poll(self, true)` | `[votes := {self}]`（V1） | ⇒ `LTimeout`（与上一行同段；`sent` 见下行） |
| 对每个 voter ≠ self | `→ MsgRequestVote{term, last_index, last_term, commit, commit_term}` | 同段的语义 `Send(RequestVote)`，wire 副本 N 条（E1） |
| `poll` 直接 Won（单节点） | 见 3.2 `become_leader` | 同组内继续闭合 `LBecomeLeader`、`LClientRequest` |

`hup` 里 `has_unapplied_conf_changes` 是纯读（门内恒 false）；Leader 收到 MsgHup 直接 return（stutter）。

**`step` 的 `MsgRequestVote` 分支**（前奏之后，`m.term == self.term`）：

| 条件 | 效果 | 归属 |
|---|---|---|
| `can_vote ∧ up_to_date ∧ priority`（门内 priority 恒过） | `→ VoteResponse{term: m.term, granted}`；`(election_elapsed := 0)`；`[vote := from]` | ⇒ `LGrantVote`（guard `!has_voted ∨ voted_for == from` 由 `can_vote` 蕴含；`candidate_log_ok` = `is_up_to_date`） |
| 否则 | `→ VoteResponse{term: self.term, reject, commit, commit_term}`；然后 `maybe_commit_by_vote` | ⇒ `LRejectVote`；见 **B1**（`leader_id != INVALID` 的拒绝无 spec 理由） |
| `maybe_commit_by_vote`（拒绝路径尾部） | `m.commit > committed ∧ !Leader ∧ term(m.commit) == m.commit_term` → `[committed := m.commit]` | ⇒ `LCommitByVote(vote_term = m.term)`，同组第二段；`has_unapplied_conf_changes` 门内 false |

Candidate/Leader 在本任期收到 RequestVote：`vote == self` → `can_vote` 假 → 拒绝，spec 理由 2（已投他人）成立。

**`step_candidate` 的 `MsgRequestVoteResponse`** → `poll(from, !reject)`：

| 结果 | 效果 | 归属 |
|---|---|---|
| Pending，granted | `[votes += from]`（V1） | ⇒ `LReceiveVoteGranted`（`vote_term == current_term` 由前奏保证） |
| Pending，rejected | `(votes[from] := false)` | stutter（拒票计数未标记） |
| Won | `become_leader`：`reset(term)`（同任期，term/vote 不动；`reset_votes` 清具体值，V1 冻结；progress 全清零，V2 视图 ∅）；`(leader_id)`；`[state := Leader]`；`(uncommitted_state, self progress become_replicate, pending_conf_index)` | ⇒ `LBecomeLeader`（`votes_granted.len() >= quorum` 由 `tally_votes` 的 majority 蕴含，需 `c_bound`：`c.servers` = voters） |
| Won（续） | `append_entry([Entry::default()])` → `[log.push({term, empty})]` | ⇒ `LClientRequest(value_view(empty))`，同组第二段 |
| Won（续） | `bcast_append` → 每个 follower 一条 `MsgAppend` | 每条 ⇒ `LSendAppendEntries`（见 3.3） |
| Lost | `become_follower(term, INVALID)`（同任期）：`[votes := ∅]` `[state := Follower]` `(progress reset)` | ⇒ `LLoseElection` |
| 之后 `maybe_commit_by_vote(&m)` | 同 3.2 | ⇒ `LCommitByVote`（刚当选的 Leader 直接 return） |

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
| `maybe_append` 返回 `Some(_, last)` | `[log := 按 maybe_append 的函数式 ensures]`：conflict = 0 → 不变（H1 重复投递）；conflict = prev+1 → `take(prev).push(e)`（H2，`conflict > committed` 否则 fatal）；无条目 → 不变；`[committed := max(old, min(m.commit, last))]`；`→ MsgAppendResponse{index: last}` | ⇒ `LFollowerAppendEntries`：`ae_log_after`、`ae_commit_after` 与 ensures 逐项对应；`prev_log_ok` = `match_term` 成立；`truncate_ok` = conflict 检查 |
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
  （重启）不是 `LInit`：Restart 不建模（roadmap §6），证书只覆盖新起节点。

## 4. 17 个动作的落点总表

| 动作 | raft-rs 落点 | 触发 |
|---|---|---|
| `LTimeout` | `tick_election` → `hup` → `campaign_kind` | Tick |
| `LStepDown` | `step` 前奏 `become_follower(m.term > term)` | Recv（任意消息） |
| `LGrantVote` / `LRejectVote` | `step` 的 RequestVote 分支 | Recv(RequestVote) |
| `LReceiveVoteGranted` / `LBecomeLeader` / `LLoseElection` | `poll` 的三种结果；`step_candidate` 收同任期 Append/Heartbeat 也是 `LLoseElection` | Recv(VoteResponse / AppendEntries) |
| `LClientRequest` | `append_entry`：`become_leader` 的空条目、`MsgPropose` | Recv(VoteResponse) 组内 / Tick |
| `LSendAppendEntries` | `maybe_send_append`、`send_heartbeat` | Tick / Recv 组内均可（H6） |
| `LHandleAppendResponse` / `LHandleAppendReject` | `handle_append_response` | Recv(AppendResponse) |
| `LAdvanceCommitIndex` | `maybe_commit`（响应路径、`on_persist_entries`） | Recv / Tick |
| `LFollowerAppendEntries` / `LFollowerStaleAppend` / `LRejectAppendEntries` | `handle_append_entries` 三条路径 | Recv(AppendEntries) |
| `LFollowerHeartbeat` | `handle_heartbeat` | Recv(AppendEntries 心跳视图) |
| `LCommitByVote` | `maybe_commit_by_vote`（拒票路径、投票响应路径） | Recv(RequestVote / VoteResponse) |

## 5. 阻塞与待办

| # | 类型 | 内容 | 处理 |
|---|---|---|---|
| **B1** | spec 放宽 | raft-rs 的 `can_vote` 多一个条件：`vote == INVALID` 时还要求 `leader_id == INVALID`（本任期已知 leader 则拒票，etcd 的防扰动规则）。场景：F 先收 leader Y 的 `MsgAppend(T)`（`vote` 清零、`leader_id = Y`），再收候选人 X 的 `RequestVote(T)`，X 日志够新 → raft-rs 拒绝，但 `LRejectVote` 的三个理由（任期过期 / 已投他人 / 日志不够新）都不成立，也不能闭合 `LGrantVote` | 把 `LRejectVote` 的 guard 放宽为 `true`：拒票永远安全（只减少授出的票，效果不改状态，发的响应无人计数），安全证明不依赖拒票理由。raft.tla 的三条理由降为注释。**需改 spec + 复验** |
| B2 | 视图 | `LBecomeLeader` 保留 `votes_granted`，raft-rs `reset` 清空 | V1 角色冻结视图，不改 spec |
| B3 | 视图 | `LStepDown` 保留 `match_index`，raft-rs `reset` 清零 | V2 leader 冻结视图，不改 spec |
| **B4** | 边界条件 | `LHandleAppendResponse` 要求 `new_match <= log.len()`，raft-rs 不检查（错值会在之后 `commit_to` fatal） | 加进 `step_pre(m)`：`MsgAppendResponse ∧ !reject ⟹ m.index <= raft_log.last_index()`，宿主在网络边界丢弃违例消息（与现有 `m.index < u64::MAX` 同类） |
| B5 | 已退役 | `LSendAppendEntriesAdvance` 在 V3 下无人闭合；标本也不用 | 同日删除（18 → 17 分支） |
| B6 | 边界条件 | spec 单条载荷；raft-rs 收到多条 entries 的 `MsgAppend` 无对应动作 | `step_pre`：`MsgAppend ⟹ m.entries.len() <= 1`（门内 leader 只发单条，宿主边界拒收多条） |
| B7 | 受信 abort | `handle_heartbeat` 的 `commit_to(m.commit > last)`、`handle_append_entries` 的 `hint_term.is_none()`、`maybe_append` 的 `conflict <= committed` 三处 fatal | 不是闭合义务；A3 只闭合非 fatal 路径。**0b-0（2026-09-22）已撤销**：`abort` 改 `requires false`，三处分别成为 B22、已证不可达、已证不可达（账见 port-audit §4.5） |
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
| B22 | 边界条件（0b-0） | 心跳 `commit > last_index` 时 `commit_to` abort；正确 leader 发 `min(matched, committed)`，畸形消息才触发 | `step_pre`：`MsgHeartbeat ⟹ m.commit <= last`；`valid_incoming` 同步 |
| B23 | 宿主契约（0b-0） | `become_leader` 断言 `last_index == persisted`（上游注释：投票消息在持久化之后才发，候选人期间日志不变；单节点直接当选） | `step_pre`：Candidate 收 VoteResponse ⟹ `persisted == last`；单 voter 收 MsgHup/MsgTimeoutNow ⟹ 同上（`singleton_persisted`）；`RawNode::tick`/`campaign` 同；`valid_incoming` 判定 |

## 6. A3 施工顺序（按 §3 的组）

1. 视图与 ghost 字段：`log_view`（已有）、`votes_g`、`match_g`、`next_g`、`vote ↦ (has_voted, voted_for)`；
   `coupled()` / `c_bound()`；`step_pre` 补 B4/B6/B10；B1 改 spec。
2. 选举组：`step` 前奏（`LStepDown`）→ RequestVote 分支（`LGrantVote`/`LRejectVote`/`LCommitByVote`）
   → `poll`（`LReceiveVoteGranted`/`LBecomeLeader`+`LClientRequest`/`LLoseElection`）→ `tick_election`（`LTimeout` + E1）。
3. 复制组：`maybe_send_append`/`send_heartbeat`（`LSendAppendEntries`）→ `handle_append_entries`（三段）
   → `handle_heartbeat` → `handle_append_response`（`LHandleAppendResponse`/`LHandleAppendReject`/`LAdvanceCommitIndex`）
   → `on_persist_entries`。
4. 宿主组：`RawNode::ready`/`advance` 的 `fully_closed` 出口合同；`msgs` 的发射耦合消费端。

### 6.1 进度

- **第 1 步（耦合层）完成，2026-09-08**：port 自有文件 `src/ports/raftrs/coupling.rs`。
  - `Raft` 新增 ghost 字段 `log` / `c` / `votes_g` / `match_g` / `next_g`（编译期擦除，零运行时状态）；
    `Raft::new`（受信）的 ensures 记录它们的初值、字面量的固定字段（`msgs` 空、
    `pending_request_snapshot`、配置拷贝项）和 `confchange::restore` 的
    "每个配置 id 都有 progress"。
  - 视图：`msg_view`（§2.1 的表）、`state_view`（§1 的 α：`has_voted = vote != 0`）、
    `votes_view`（V1）/ `match_view`（V2，去掉自己和 0）；`coupled() = replay(log) == state_view`。
  - 不变量 `inv = wf ∧ gate ∧ c_bound ∧ coupled ∧ role_inv ∧ wire_ok ∧ log_inv ∧ fully_closed ∧ log wf`。
    `gate` 是配置门的状态化（uncompacted、无快照请求、无 transfer、无 joint/learner、
    `progress.dom() == voters`、`votes.dom() ⊆ voters`）；`role_inv` 是 V1/V2 的角色冻结；
    `wire_ok` 是 E1（`msgs` 里每条都是 log 里某个 `Send` 的拷贝）。
  - ghost 操作 `open_recv` / `open_tick` / `ghost_set` / `ghost_send` / `close_seg`：
    只加不改（样本 ghost_log_exp.rs 的原则）。
  - 起点：`RawNode::new_gated` 在 exec 里检查配置形状（非 joint、无 learner、无 auto_leave），
    绑定 `c`，证 `inv` 且 `log == []`（`lemma_init_coupled`：空 log 回放 == 初始视图，即 LInit）。
  - `step_pre` 补三条：`!gated_msg_type_spec`（门内类型）、线上响应来自已配置 peer
    （原 `RawNode::step` 的检查，收进验证区入口）、心跳响应无 read-index 上下文。
    `valid_incoming` 同步判定。三个门外 API（`report_snapshot` / `transfer_leader` /
    `read_index`）标 `requires outside_gate()`（= false）：无验证调用方，宿主合同保持不可达。
  - `tick` / `tick_heartbeat` 加 `!check_quorum`（门内恒假，MsgCheckQuorum 自步不可达）。
- **第 2、3、4 步（选举组、复制组、宿主出口）完成，2026-09-08**：17 个原子动作全部在 port 里闭合。
  - 段纪律：`step` 对 wire 消息开 Recv 组（`open_recv_if`），本地消息（term 0）不开组；
    高任期先闭 LStepDown；处理器在同一 Recv 触发下闭自己的动作；什么都没做的组由 `settle`
    回滚开组项。自发动作（LTimeout、LClientRequest、LAdvanceCommitIndex、LSendAppendEntries）
    各自开 Tick 组。
  - 发送：`RaftCore` 的发送函数给出函数式 ensures（`append_send_ok` / `heartbeat_send_ok`：
    消息的 prev/entry/commit 与 α 一致，至多一条 entry），`Raft` 层包装在调用后用 `ghost_emit`
    把新入队的每条消息记成一段 (Tick, Send, Close LSendAppendEntries)——规则 E1 的实现。
    RequestVote 广播是同一语义 Send 的 N−1 份拷贝（`lemma_wire_ok_copy`）。
  - `poll` 带 ghost 参数 `campaign`：自投票段闭 LTimeout（Send 在 `poll` 里、拷贝在 `campaign_kind`
    的循环里），peer 的授票闭 LReceiveVoteGranted；Won 走 `become_leader`（闭 LBecomeLeader，
    再经 `append_entry` 闭 LClientRequest）后 `bcast_append`；Lost 闭 LLoseElection。
  - LAdvanceCommitIndex 的多数派守卫：`committed_index` 的 ensures 给出见证集 `w`（排序 shim 的
    置换见证 + 无重复枚举），`lemma_replicator_count` 把它映射到 spec 的 `replicator_count`。
  - `RawNode::wf` 含 `raft.inv()`：`ready` / `advance` / `on_persist_ready` / `propose` / `tick` /
    `campaign` / `step_checked` 都保持它，即宿主循环每个出口 log 全闭合。门外 API
    （`request_snapshot`、`on_entries_fetched`、`skip_bcast_commit`、`set_batch_append`）标
    `outside_gate()`。
  - 新增边界条件 B12–B19（§5）。`step` 加 `#[verifier::rlimit(120)]`（分发器一个函数体
    承载全部分支；投票分支的证明已抽成 `lemma_grant_vote` / `lemma_reject_vote`）。
- **A4（组合定理）完成，2026-09-08**：见 `raftrs-composition.md`。索引空间改为 rank（视图、
  标签、`c_bound` 全部换算），Entry 带路由端点（`Recv(src, m)` / `Send(dst, m)`），`routed`
  进 `inv_core`，close 加第三张票 `seg_dsts_ok`，B20，`theorem_compose` / `theorem_compose_safety`
  与桥 `lemma_node_cert`。

## 7. 信任基最小化（2026-09-08 裁决：能挪进验证区的都挪）

§5 的边界条件如果只写在 `step_pre` 里，就是宿主（tikv 的普通 Rust）替我们保证的信任
假设，不是机器检查。裁决：port 自己提供验证过的入口，把检查变成证明，宿主只负责
"调对函数"这一行控制流。

| 项 | 现在 | 挪进验证区的做法 | 挪完后剩下的信任 |
|---|---|---|---|
| 消息合法性（`step_pre`：B4/B6/B10 + 已有条款） | `step` 的 `requires`，宿主保证 | port 新增 `Raft::step_checked(m)` / `RawNode::step_checked(m)`：先调验证过的 `valid_incoming(&self, &m)`（`ensures r ==> step_pre(m)`），不合法返回 `Err`，合法才调原 `step`。原 `step` 原样保留，包装函数记入 audit 账本（T 类） | 宿主调的是 `step_checked` 而不是 `step` |
| 配置门（`max_size_per_msg = 0`、`pre_vote = false`、…） | 文档条款 | `RawNode::new` 检查 config，不合门拒绝构造，`ensures` 携带门条款；`step_pre` 排除门外消息类型 | 无 |
| 空存储启动 | 文档条款 | `RawNode::new` 核对 store 为空，`ensures` 初始状态满足 `LInit`；非空 store 明确返回"不在证书内"的错误码或单独入口 | 无（重启不建模是范围声明） |
| Ready/advance 的持久化契约 | `advance*` 的 `requires persist_contract` | `advance*` 自行核对 `records` 与 store 的 `last_index`/term，不符返回错误 | 无 |
| Storage 实现（tikv `PeerStorage`） | trait 契约 `requires/ensures` | 挪不进去：RocksDB 上的普通 Rust | **受信组件**，与 IronFleet 信任磁盘同级 |
| 三处 `fatal!`（`commit_to` 越界、`hint_term` 为 None、冲突低于 commit） | `shims::abort`，受信 | 可选：A3 之后证不可达 | **崩溃即安全**的论证（进程终止不产生任何一步） |
| `Raft::new` 的受信假设（hard_state.term < MAX、`confchange::restore` 保 wf） | `external_body` 契约 | 空存储启动下前者平凡；后者随成员变更门外 | 与"空存储启动"合并 |

最终证书的信任基：Storage 实现、宿主调用验证过的入口、abort 即安全。其余全部是
Verus 检查过的。

**落地（2026-09-08，同日）**：`Raft::valid_incoming`（`ensures r ==> step_pre(m)`，含 B4/B6/B10）
与 `Raft::step_checked` / `RawNode::step_checked`（门外消息类型 `StepOutsideGate`，验证不过
`StepInvalid`）；`RawNode::new_gated`（`config_in_gate` + 空存储 + 零 hard state，
`ensures` term/vote/commit/last_index 全为 0、Follower、无票、无记录，即 `LInit` 的 port
侧读数；`Raft::new` 的受信契约补记了空存储下的起始状态）；`RawNode::advance_checked`
（`persist_records_check` 核对记录编号与日志索引；`persist_contract` 拆为可查的
`persist_records_ok` 与受信的 `persist_storage_ok`）；`Storage::spec_hard_state` 进 trait。
B1 同日落地：`LRejectVote` 去掉 guard。
