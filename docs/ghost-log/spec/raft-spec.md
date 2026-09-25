# 原子 Raft spec：对表、硬化史与安全证明架构

> 2026-09-22 由两份已删除的文件合并而成（对表记录与第三轮硬化记录，见 git 历史）。对象：`src/protocol/Raft/raft.rs`（精化目标：`LInit` + 17 个原子动作 + helper；阶段 1
> 的复合层在 `raft_composite.rs`）、`raft_refinement.rs::LNextAtomic`（18 分支）、安全证明
> `refinement_proof/`。锚点：Ongaro 的 raft.tla（corpus 钉住的 `original.tla`）与 Raft 论文 §5；
> 自 A0 第二轮起的锚点是 raft-rs 的实际行为（闭合性透镜："raft-rs 的 log 能否逐段闭合到 spec"，
> log 吸收形状，不吸收账面不等）。

## 1. 逐动作对表（2026-09-08 现状）

| raft.tla | 我们 | 差别 |
|---|---|---|
| Timeout | `LTimeout` | raft.tla 自投票走消息，我们直接把自己放进 `votes_granted`（raft-rs 做法） |
| RequestVote / HandleRequestVoteRequest | `LTimeout` 发送、`LGrantVote` / `LRejectVote` | 授票一致；拒票我们无 guard（任何请求都可拒，B1：raft-rs 在本任期已知 leader 时拒票，raft.tla 无此理由；拒票永远安全）；raft-rs 随投票请求 / 拒票附带的 commit 位置在 spec 里是另一条消息 `CommitInfo`（H3，`LShareCommit` / `LLearnCommit`） |
| HandleRequestVoteResponse | `LReceiveVoteGranted` | raft.tla 还记 `votesResponded`，我们不记 |
| BecomeLeader | `LBecomeLeader` | raft.tla 初始化 nextIndex = Len+1、matchIndex = 0；我们置空 map（next_index 在 A3 是未标记的影子字段） |
| ClientRequest | `LClientRequest` | 一致；raft-rs 当选时追加的空条目也经此闭合（value_view 读空载荷） |
| AppendEntries（发送） | `LSendAppendEntries` | raft.tla 也是每条消息至多一个 entry；commit 上界 raft.tla 是 min(commit, lastEntry)，我们是 leader commit 加心跳的 acked 界（`heartbeat_commit_ok`），follower 侧再按载荷终点封顶，效果相同；另可捎带一条待答读的 context（`read_ctx`，A8，raft.tla 没有 ReadIndex） |
| HandleAppendEntriesRequest | `LRejectAppendEntries` / `LFollowerAppendEntries` / `LFollowerHeartbeat` | raft.tla 冲突时每步截一条，我们一步截到 prev 再追加（`ae_log_after`，raft-rs 做法，截断只在 commit 之上：`truncate_ok`）；raft.tla 候选者收同任期 AE 先单独一步退 follower，我们折进动作 |
| HandleAppendEntriesResponse | `LHandleAppendResponse` / `LHandleAppendReject` | 成功路径一致（且只在 leader 当前任期计数，H8）；失败 raft.tla 是 max(next−1, 1)，我们允许 [1, len+1] 内任意目标（raft-rs 的 hint），是超集 |
| AdvanceCommitIndex | `LAdvanceCommitIndex` | 一致，含 quorum 复制 guard 与只提交本任期条目 |
| UpdateTerm | `LStepDown` | 一致；每个 handler 内部另折一份 `step_down_if_needed` |
| DropStaleResponse / DuplicateMessage / DropMessage | 无对应动作 | 网络是只增不减的集合，重复投递和丢包隐含在模型里，效果等价 |
| **Restart** | **无** | 未建模崩溃重启与持久化边界；对 tikv 是真实缺口，见 §6 |

我们多出、raft.tla 没有的动作（都是 raft-rs 行为，安全证明已覆盖）：`LShareCommit` / `LLearnCommit`
（maybe_commit_by_vote，2026-09-24 前叫 `LCommitByVote`）、`LFollowerStaleAppend`（`m.index < committed` 捷径）、`LLoseElection`
（多数拒票后同任期退位）、`LHandleAppendReject` 的 hint 回退。

**门外功能与 spec 的关系**（A7–A10 的依据）：spec 是抽象状态机（任期、角色、投票、日志、提交位置、
match/next），不是机制清单。refinement 只要求代码每一步引起的抽象状态变化落在某个允许的变迁里。
priority（只多拒票，守卫已是 true）、group commit（更保守的提交位置仍满足守卫）、提议转发（leader 侧
就是 ClientRequest）、batching（k 次同一动作）落在已有变迁里，不需要新动作；check_quorum 的同任期退位、
ReadIndex、成员变更、快照才真的在 spec 外，要加动作。

**pre-vote 的更正（A7，2026-09-22）**：pre-vote 那一轮本身不改状态，但它**不是**纯 stutter，原因有二，
都是"消息必须被模型看见"：(1) 高任期节点对 PreVote 的拒绝响应带着它的任期，pre-candidate 收到后真的
step down，而分布式模型的 LStepDown 绑定在一个收到的包上（`causal`），没有包就没有这一步；(2) raft-rs 的
`maybe_commit_by_vote` 也消费 PreVote / PreVoteResponse 携带的 commit 位置（H3 的 tikv 扩展作用于 pre-vote），
LCommitByVote 需要包上的 commit 不变量。把 PreVote 编码成任期 0 或负任期的 RequestVote 都撞上 RequestVote
的包不变量（`RequestVoteSenderState` 等），所以最后按 etcd 自己的 TLA+ 的做法加了两个消息类型
`PreVote` / `PreVoteResponse`（与 raft-rs 的 MsgRequestPreVote / Resp 一一对应）和三个不改状态的动作：
`LPreVote`（Follower 广播 `PreVote{term+1, …, commit}`）、`LGrantPreVote`（回 `{term: 问的任期, granted}`，
永远不被计票：它不是 VoteResponse）、`LRejectPreVote`（回 `{term: 当前任期, rejected, commit 或 0/0}`）。
分布式模型里 PreVote 包可触发 StepDown（模型允许、raft-rs 不做）/ Grant / Reject / CommitByVote，
PreVoteResponse 包可触发 StepDown / CommitByVote。安全证明：三个动作都不改状态，只多一种包；
`VoteCommitInfoOk` 覆盖新包。LNextAtomic 18 → 21 分支。

端口侧接上后又逼出一处 spec 改动和一处"不改"（A7-2，同日）：(a) `LRejectAppendEntries` 加第四守卫
`prev == 0 ∧ !has_entry`——prev 0 的空 AE 什么都不改，follower 可以用 0 拒绝回答它；raft-rs 在
`pre_vote` / `check_quorum` 下对低任期 leader 的回应和对这种空 AE 的接受应答是同一 wire 形状（非拒绝、
index 0），视图统一读作 0 拒绝。(b) `LCommitByVote` 的 `vote_term <= current_term` **保留**：raft-rs 对高任期
PreVote 也做 commit-by-vote，放宽守卫要把安全证明的 commit 见证（`ServerCommitPrefix` 的"由 ≤ 本任期的
某任期提交"）改掉，而那条见证正是 H4 捷径（prev < commit ⟹ 答 match = commit）的论证：跨任期继承的
commit 对中间任期 leader 的日志不成立。这条路径按 B26 挡在端口边界外，记为 finding。

**pre-vote 的精简（spec 精简第一项，2026-09-24）**：上面那套 pre-vote 专用机制退役。现在 spec 里只有一个
与 pre-vote 无关的一般机制：消息 `CommitInfo { term, commit, commit_term }`（发送者当前任期、它担保的
已提交位置和那条日志的任期，0/0 表示"没有"），动作 `LShareCommit(commit, commit_term)`（任何节点、任何
时候、状态不变、一条广播包，要求位置不超过自己的 commit 且任期对得上）和 `LLearnCommit(info_term, commit,
commit_term)`（非 leader、本地那条的任期对得上就把 commit 推过去；取代 `LCommitByVote`，守卫原样保留）。
`PreVote` / `PreVoteResponse` 两种消息、`LPreVote` / `LGrantPreVote` / `LRejectPreVote` 三个动作删掉，
`RequestVote` / `VoteResponse` 的 `commit` / `commit_term` 字段删掉（回到 raft.tla 的形状）。port 版代码
一侧：pre-vote 请求 ↦ `CommitInfo{term − 1, …}`，pre-vote 拒绝回复 ↦ `CommitInfo{term, …}`，pre-vote
同意回复 ↦ 不建模（零分量消息），投票请求 / 回复 ↦ 原消息 + 一条 `CommitInfo`（一对多，和批量 append
一条消息读作几个分量是同一个办法）。`ReadIndexResp` 仍直接触发 `LLearnCommit`（它自带 leader 的 commit 位置；leader 一段里连发多条
答复，塞不下第二个分量）。安全证明：`VoteCommitInfoOk` 改成 `CommitInfoOk`（网络里每条 `CommitInfo` 和
每条读答复都是真的），pre-vote 的证明分支删掉。`LLearnCommit` 的 `info_term <= current_term`（B26）这次
**没有**去掉：去掉它要放宽 `ServerCommitPrefix` / `ResponsesAgree` / `VotesAgree`，而 follower 从更高任期
学到的 commit 会让 H4 捷径对过时 leader 发出假的复制应答，反驳要沿选举先后而不是任期大小做归纳，A9 的
`TermConfigOk`（选举点由更早任期提交）也一并受影响；账在 roadmap.md。净变化：删 4 个动作、2 种消息、
2 组字段，加 2 个动作、1 种消息；B26 收窄到"pre-vote 请求的任期比本节点高 2 以上"，B24 保留（同意回复
不带 commit 位置，改为视图约定的前提）。LNextAtomic 28 → 26 分支（A9 的三条成员变更动作在内；此前的计数漏了它们）。

**A7-4 再加一个动作 `LAbdicate`**：raft-rs 的 check_quorum 让 leader 在**同任期**退成 follower（一个选举
周期内活跃 follower 不过半）。`LStepDown` 要更高任期、`LLoseElection` 要 Candidate，都不匹配，而这一步改
建模状态（role、计票）不能当 stutter。`LAbdicate`：Leader ⟹ Follower、`votes_granted := ∅`、其余不动、
不发包（与 LLoseElection 同形，只是前置角色不同）。安全性：该任期的选票已投出，不会再选出第二个 leader，
关于 leader 的不变量对退位后的节点变成空真；`invariants.rs` 对 LNextAtomic 逐支的论证无需改动即通过。
LNextAtomic 21 → 22 分支。

**合并（spec 精简第三项，2026-09-25）**：`LLoseElection` 和 `LAbdicate` 除了前置角色（Candidate / Leader）完全同形，
合成一个没有守卫的 `LStepAside`——任何节点随时可以在当前任期退回 Follower，清空计票和读队列，投过的票保留。
什么时候退是实现策略，不是安全内容：该任期的票已经投出，退了也选不出第二个 leader，已提交的东西也不会丢。
证明侧两条 kind 的 arm 本来就一样，合一即过。LNextAtomic 27 → 26 分支。

## 2. 有意的建模选择（与 raft.tla 的受控偏差）

| 选择 | raft.tla | 我们 | 理由 |
|---|---|---|---|
| AppendEntries 载荷 | 至多一条 entry（SubSeq 到 min(Len, next)） | 单条（has_entry: bool） | 与 raft.tla 同粒度；raft-rs 的批量经配置门 `max_size_per_msg = 0` 对齐，A7 用 BR1–BR3 放开 |
| 日志冲突处理 | 每步截一条 | 一步截到 prev 再追加，且只在 commit_index 之上（H2） | raft-rs `maybe_append` 的粒度；安全证明按历史变量重建后不依赖只追加 |
| 重复投递的 AE | "already done" 分支 | `ae_log_after` 幂等（H1） | 等价 |
| follower 的 commit 更新 | `commitIndex' = m.mcommitIndex`（可能变小） | `ae_commit_after` / `heartbeat_commit_after`，永不回退 | raft-rs `commit_to` 语义；更保守 |
| 心跳 | 空 entries 的 AppendEntries | `LFollowerHeartbeat`：prev 0 的空 AE，发送侧 commit 受 acked 界 | raft-rs 的 MsgHeartbeat 视图；acked 界是安全所需（否则 follower 可提交未验证尾部） |
| 拒绝响应的 match_index | m_matchIndex = 0 | 0 | 一致 |
| 拒绝时的 term 更新 | UpdateTerm 独立动作先行 | `LStepDown` 独立动作 + handler 内折叠 | 两者皆为合法原子分解 |
| 网络模型 | 消息 bag（可丢/可重） | 分布式模型是只增集合；ghost-log 层按段计 sent_packets | 等价；raft-rs 的发射耦合于 msgs 入队处 |
| guard 挂在哪一层 | — | guard 附着在 **LNextAtomic 的析取分支**上，不在效果谓词体内 | transpiler 生成码（`raft_gen.rs`）的 ensures 直接引用效果谓词，生成码不可手改；挂在精化目标层使生成码与 refinement_proof 零触碰 |
| 成员变更 / 快照 / ReadIndex / Restart | 扩展版本有前三者，主干有 Restart | 未建模（配置门；Restart 见 §6） | 分期扩展（A8–A10）；PreVote 已于 A7-2 建模（§1） |

## 3. 硬化史（A0，三轮，2026-09-06 → 09-08）

每轮的判据相同：raft-rs 门内路径上每一次标记字段写入、每一次 `msgs` 入队都要有归属动作，
没有归属的是硬阻塞。三轮共加了 9 个动作、改了 4 个消息类型，最后一轮重建了安全证明。

**第一轮（照 raft.tla 补洞）**：RequestVote 的 up-to-date 检查（`candidate_log_ok`）、AppendEntries 的
prev-log 一致性（`prev_log_ok` + `append_pos_ok`）、AppendEntriesResponse success=FALSE
（新动作 `LRejectAppendEntries`；此前 impl 静默丢弃）。硬化过程中验证器抓出一条真实教训：已闭合
StepDown 的路径不能回滚（回滚已结账的段会破坏耦合）。

**第二轮（按 raft-rs 闭合性补动作）**：`LRejectVote`（拒票发送）、`LLoseElection`（多数拒票后同任期
退位；保留 has_voted/voted_for，否则允许双投）、配置门条款（`max_size_per_msg = 0`、`pre_vote = false`、
`check_quorum = false`，后迁入 `../raftrs/port-audit.md` §3.3）。同轮把安全证明从复合 `LNext` 改挂到
`LNextAtomic`（10.6k 行不变量证明只改 5 个引理），暴露两个原子层的洞并修补：`LReceiveVoteGranted`
不检查 `vote_term == current_term`（直击 ElectionSafety）；`LHandleAppendResponse` 的参数与响应字段
无绑定，leader 可记任意 match_index（直击 MatchIndexImpliesLogAgreement）。两个洞此前被 oracle 方向掩盖。
两个为 raft-rs 优化另起的动作（`LSendAppendEntriesAdvance`、`LHandleAppendRejectTo`）在 A3 的
next_index 影子视图（V3）下无人闭合，退役。

**第三轮（截断、旧 term 复制、消息双射）**：逐效果对账 follower 追加路径后挖出 H1–H8，spec 从"无截断、
只尾部追加、leader 只复制本 term 条目"推到 raft.tla 的真实日志模型。

| # | raft-rs 行为 | 修法 |
|---|---|---|
| H1 | `maybe_append`：条目已存在且 term 相同，不改日志回 success | `ae_log_after` 幂等 |
| H2 | `maybe_append`：prev 匹配但 term 冲突 → 截断未提交尾部后追加（`conflict ≤ committed` 则 fatal） | 截断进 spec：`s_.log = log.take(prev).push(entry)`，guard `prev ≥ commit_index`（`truncate_ok`）；安全证明需在截断下重建 |
| H3 | `maybe_commit_by_vote`：拒票时若本地 `term(m.commit) == m.commit_term` 则 commit 推到 `m.commit` | 新动作 `LCommitByVote`；RequestVote / VoteResponse 增 `commit, commit_term`；消息不变量"指向已提交前缀"。2026-09-24 起改为独立消息 `CommitInfo` 与 `LShareCommit` / `LLearnCommit`（§1 末） |
| H4 | `handle_append_entries` 捷径：`m.index < committed` 直接回 success，match = committed | 新动作 `LFollowerStaleAppend` |
| H5 | RequestVoteResponse 不携带 voter 的 last_log | spec 消息删去两字段 |
| H6 | 自发动作在消息组内发生（收到响应后 `bcast_append`、当选后追加空条目） | `label_compatible`：自发动作对任意触发者兼容（只改 log 层） |
| H7 | 新 leader 把**旧 term** 的条目复制给落后的 follower | AppendEntries 增 `entry_term`；发送 guard 放开到任意 `log[prev]` |
| H8 | `step` 丢弃 `m.term < self.term` 的 AppendResponse | 分支级 guard `rt == s.current_term`（有截断后旧 term 的 match 不安全） |

同轮暴露旧 spec 两处不安全点（此前被 composite 层控制流掩盖、安全证明里以 assume 跳过）：心跳的
leader_commit 无上界，follower 可能提交自己未经核对的尾部（现 `heartbeat_commit_ok`：
`commit ≤ match_index[follower]`，即 raft-rs 的 `min(matched, committed)`）；无条目 AppendEntries 在
prev > 0 处按 `min(commit, len)` 提交（现分支级 guard `!has_entry ⟹ prev == 0`）。消息类型改为与
raft-rs 的 MsgRequestVote / MsgRequestVoteResponse / MsgAppend / MsgAppendResponse 一一对应：

```
RequestVote    { term, candidate, last_log_index, last_log_term, commit, commit_term }
VoteResponse   { term, granted, voter, commit, commit_term }
AppendEntries  { term, leader, prev_index, prev_term, entry_term, value, has_entry, leader_commit }
AppendResponse { term, success, match_index, follower }
```

（2026-09-24 起 `RequestVote` / `VoteResponse` 不再带 `commit` / `commit_term`，那两个字段成了独立消息
`CommitInfo { term, commit, commit_term }`，见 §1 末的精简记录。）

同日的拆分与清理：`raft.rs` 只留精化目标，复合层搬到 `raft_composite.rs`（转译器 `--extra-input`
拼接）；`LNextAtomic` 收到 18 分支（严格分支摘掉，`LFollowerHeartbeat` 独立）；通用动作去掉
`Any` / `To` 后缀；oracle（`raft_refinement.rs`）改证严格步 ⇒ 通用步，`oracle_domain` 加两条域限制。
B1（`LRejectVote` 去掉 guard）安全证明零修改通过。

**A8 加四个动作、三种消息（ReadIndex，Safe 模式，2026-09-23）**。raft-rs 的 ReadIndex（etcd 的做法）：
leader 收到读请求时记下当前 commit 位置（读索引），把请求的 context 挂在心跳上发给 follower，
follower 的心跳应答原样带回 context，leader 收齐多数派的回声后才把读索引交给宿主（本地读进
`read_states`，转发来的读回 `MsgReadIndexResp`）。宿主再等 applied 追上读索引才执行读。**要证的性质
（强的一档）**：leader 交出的每个读索引，都不小于请求到达时全集群已提交的长度——即"读请求之前在
任何地方提交的写，读都能看到"（线性一致读的核心；"applied 追上 commit 再读"是宿主义务，spec 不建模
applied）。

状态加两个字段（`LState.pending_reads: Seq<LReadReq>`：每条 `{ctx, read_index, has_origin, origin, acks}`，
按请求顺序；`served_ctxs: Set<int>`：本任期已答完的 context）；三种消息：`ReadProbe{term, ctx}`（心跳
上的 context，`msg_view_at` 把带 context 的心跳读作两个分量）、`ReadAck{term, ctx, voter}`（心跳应答的
第二分量）、`ReadIndexResp{term, ctx, index, origin}`。前两种 2026-09-25 并回心跳，成了 `AppendEntries` /
`AppendResponse` 上的 `read_ctx` 字段（见本节后面的"读探针搭心跳"），下表是并入之后的样子。四个动作，均只做 refinement target（不 transpile，
放在 `read_index.rs`，因为 transpiler 的解析器不认量词属性）：

| 动作 | raft-rs | 守卫 / 效果 |
|---|---|---|
| `LReadRequest(ctx, has_origin, origin)` | `step_leader` 的 `MsgReadIndex`（本地或转发来的请求，模型看不见的消息，Tick 组） | Leader、`log[commit-1].term == term`（`commit_to_current_term`）、ctx 未挂起也未答过；push `{ctx, commit_index, origin, acks: {me}}`（2026-09-25 前：单节点集群在这一步里立即答复；现在答复统一走 `LReadAnswer`） |
| `LSendAppendEntries(…, read_ctx)`（原 `LSendReadProbe(follower, ctx)`） | `bcast_heartbeat(_with_ctx)`：心跳带上 context | `read_ctx` 不为 0 时须是挂起的 context；发 `AppendEntries{…, read_ctx}` |
| `LFollowerHeartbeat(…, read_ctx)`（原 `LReadAck(term, ctx)`） | `handle_heartbeat`：应答原样带回 context | 应答 `AppendResponse{…, read_ctx}` 带回心跳的 `read_ctx` |
| `LReadRecvAck(term, ctx, voter)` | `handle_heartbeat_response` 的 `recv_ack` | 由 `read_ctx` 不为 0 的 `AppendResponse` 触发；Leader、同任期、ctx 挂起；给 ctx 加 voter（2026-09-25 前这一步还顺带答复凑齐 quorum 的读） |
| `LReadAnswer(ctx)`（2026-09-25） | `advance`（回声凑齐 quorum、单节点刚入队、配置变更后重判，三处同一个循环） | Leader、ctx 挂起、`acks ∩ config` 是**当前** `config` 的多数派；弹出到 ctx 为止的全部读，退役其 context，逐条回 `ReadIndexResp`（只回转发来的） |

follower 收到 `ReadIndexResp` 走已有的 `LLearnCommit(term, index, term)`（2026-09-24 前叫 `LCommitByVote`；raft-rs 的 `maybe_commit(m.index, m.term)`），
`CommitInfoOk`（原 `VoteCommitInfoOk`）覆盖这种包（读索引是 leader 本任期已提交的条目）。LNextAtomic 22 → 26 分支。

**读请求的精简（spec 精简第二项，2026-09-25）**：入队、计数、答复拆成三个动作，答复只有一条一般规则——某条待答读的
ack 是 leader**当前**配置的多数派，就把它和排在它前面的读一起答掉（`LReadAnswer`）。raft-rs 的三个捷径（单节点入队即答、
回声凑齐 quorum 立即答、配置变更后重判最新一条）都只是这条规则紧跟在相应那一步之后，不再各自成为动作里的分支；
`LReadRequest` / `LReadRecvAck` 因此只剩入队 / 计数。原先 A9 挡在门外的"apply 时 leader 有待答的读"（B35 的一条）
由此进门。队列、每条读的 ack 集合、已答 context 集合三样数据保留：队列给出"前面的读"这个顺序，ack 集合是节点本地
对回声的记录，已答集合把"context 一任期只用一次"这个 raft-rs 调用方契约（B31）写进守卫——少了它，旧一轮的回声
会被算进新一轮。安全证明：`ReadsBlocked` 等不变量不动，归纳按动作拆开（`settle_facts` 加一个"是否答复"的标志），
`lemma_ready_fresh_covered`（单节点当步答复）删掉。LNextAtomic 26 → 27 分支。

**读探针搭心跳（spec 精简第四项，2026-09-25）**：`ReadProbe` / `ReadAck` 两种消息、`LSendReadProbe` / `LReadAck`
两个动作删掉，`AppendEntries` / `AppendResponse` 各加一个 `read_ctx` 字段，0 表示不带读。leader 发 append 时可以捎上
一条待答读的 context（`LSendAppendEntries` 多一个参数，守卫只有一句：不为 0 就得是挂起的 context）；follower 处理心跳时
把它原样放进应答（`LFollowerHeartbeat`）；leader 收到 `read_ctx` 不为 0 的应答就给那条读记一票（`LReadRecvAck`）。这就是
raft-rs 在 wire 上本来的样子：心跳的 `context` 字段。spec 没有规定只有心跳能带 context，带 entry 的 append 也可以带，
只是 follower 走 `LFollowerAppendEntries` 那条路时不回声；回声只有心跳这一条路，这是 raft-rs 的做法，不影响安全。
`LReadRequest` 多了一句 `ctx != 0`（0 已经被"不带读"占了；port 版代码一侧由 B32 的"context 非空"给出）。安全证明：
`ReadProbesOk` / `ReadAcksOk` / `ReadsBlocked` 里的探针、回声换成 `read_ctx` 不为 0 的 append 和应答，论证不变。
有一处变松：原来回声的任期就是 follower 当时的任期，现在心跳可以顺带把 follower 的任期升上去，只知道回声的任期
不低于 follower 原来的任期；`ack_ok` 随任期升高只会更容易成立，所以"更高任期的选民不可能回声"照样推得出来。
LNextAtomic 26 → 24 分支，消息 8 种 → 6 种。
`read_ctxs` 用插入递归定义（vstd 的 `Set::new` 现在返回 `Option`），`read_pos` 用 `choose`（context 在
守卫下唯一）。

一个建模选择要说清楚：**context 在一个 leader 任期内只能用一次**（`served_ctxs` 守卫）。raft-rs 用
context 匹配回声，若同一 context 答完后再次请求，网络里滞留的旧回声会被算进新一轮，读索引就可能
落后于请求时的提交长度——这不是 raft-rs 的缺陷，是它文档写明的调用方契约（`ReadState` 的注释："given
a unique id as request_ctx"），spec 把它写成守卫，端口把它写成调用方前置（B31）。

## 4. 安全证明架构（历史变量 + 三条骨干不变量）

旧证明的骨架（LogAppendOnly、状态式 EntryCommittedAt）在截断下不成立，且带 13 处 `assume`
（term 归纳未闭合）。第三轮按历史变量重建，无 assume。分布式状态增加 ghost 历史（由步进关系
确定性定义，`ghost_step`）：

| ghost | 含义 | 更新 |
|---|---|---|
| `term_log: Map<T, Seq>` | term T 的 leader 的日志 | 步后 `s_` 为 Leader ⟹ `insert(T, s_.log)` |
| `term_leader: Map<T, id>` | term T 的 leader | 同上 |
| `term_voters: Map<T, Set>` | 当选时的 votes_granted | BecomeLeader |
| `term_commit: Map<T, int>` / `term_commit_quorum: Map<T, Set>` | leader 在 T **以 leader 身份**提交到的位置及其复制多数派 | BecomeLeader 置 (0, servers)；AdvanceCommitIndex 置 (N, replicators(s, N)) |
| `vote_log: Map<(v,T), Seq>` | 投票时的日志快照（**首次**投票；BecomeLeader 也为自己记一份） | 发出 granted VoteResponse / BecomeLeader |
| `pre_election_votes: Set<(v,T)>` | 投票时 T 尚无 leader | 同上，条件 `T ∉ term_log` |
| `commit_log: Seq` | 全局已提交前缀 | AdvanceCommitIndex 到 N > len 时 `:= s_.log.take(N)` |
| `read_snaps: Map<(l, ctx), int>`（A8） | 读入队时 `commit_log` 的长度：线性一致读必须看到的量 | LReadRequest 入队一条时 `insert((l, ctx), commit_log.len())` |
| `read_blocker: Map<(l, ctx), int>`（A8） | 入队时若 `commit_log.len() > read_index`，则提交到那个长度的那个任期（`blocker_of`，由 CommitLogOk 存在）；否则 -1 | 同上 |
| `ready_reads: Set<LReadyRead>`（A8） | 已答复的读 `{leader, term, ctx, index, snap}` | 每步并入 `ready_of`：本步退役的 context 各一条 |

骨干不变量：

- **LFL（LogFromLeader）**：`i.log[k].term == T ⟹ T ∈ term_log ∧ i.log.take(k+1) == term_log[T].take(k+1)`；
  对 `term_log[·]` 自身、`vote_log` 快照、`commit_log` 同样成立。⟹ LogMatching 是推论。
- **LCG（LeaderCompletenessGhost）**：`T < U` 均在 term_log ⟹ `term_log[U].take(term_commit[T]) == term_log[T].take(term_commit[T])`。
- **SCP（ServerCommitPrefix）**：`i.log.take(i.ci) == commit_log.take(i.ci)`，且 `∃ T_i ≤ i.term: i.ci ≤ term_commit[T_i]`。⟹ StateMachineSafety、GetCommittedLog 单调是推论。

消息不变量改写为对 `term_log` / `commit_log` 的陈述（AE 内容 = `term_log[T]` 片段且 `lc` 指向已提交
前缀；RequestVote / VoteResponse 的 commit 信息指向已提交前缀；leader 的 `match_index[f]` 有对应的 AR 包）。

**截断下的时间论证**用两条条件不变量承载（"要么仍一致，要么已被某个中间 term 的 leader 截断"）：

- **ARCurrent**：`AR{T, m, w} ∈ net ⟹ ∀ m' ≤ m: w.log.take(m') == term_log[T].take(m') ∨ ∃ T'' ∈ (T, w.term] ∈ term_log 与 term_log[T] 在某 j < m' 处 term 冲突`；
- **ARVote**：同上但对 `vote_log[(w,U)]`（U > T，pre-election），冲突项 T'' ∈ (T, U) **严格**。

**commit-transfer 引理**（`decreases U`）：`T < U`，`N ≤ term_commit` 候选且 `term_log[T][N-1].term == T`，
复制多数派 Q 与 `term_voters[U]` 相交于 w；ARVote 的冲突项落在 (T, U) 内，由归纳假设排除；于是 w
投票时持有 `term_log[T].take(N)`；`candidate_log_ok` + LFL 推出 `term_log[U].take(N) == term_log[T].take(N)`
（`log[N-1].term == T` 这一 guard 恰在此处保证 `L_U` 的末 term ≥ T，即 Figure 8 的排除点）。LCG 的两个
归纳情形（新 leader 当选、leader 推进 commit）都调用它。

文件：`state_machine.rs`（ghost 字段与 `ghost_step`、`RaftMessageAction`、`RaftActionProduces`）、
`log_invariants.rs`（§4 的不变量定义 + 归纳引理）、`commit_transfer.rs`（递归引理）、`step_kinds.rs`
（分支分类）、`log_induction*.rs`（逐不变量归纳，按主题分文件；每个引理只带它用到的不变量，避免 rlimit）、
`invariants.rs`（选主部分）、`committed.rs`（前缀保持改用 SCP）。

**A8 的读安全定理**（`read_invariants.rs` / `read_induction.rs`，2026-09-23）：`ReadsLinearizable(ds)`：
`∀ e ∈ ready_reads: e.snap <= e.index`，并入 `LogInvariants`（`ReadInvariants` 六条：队列良构、阻塞、
探针、回声、答复、已答复读；2026-09-25 起探针、回声是 `read_ctx` 不为 0 的 append 和应答）。论证是 raft-rs 自己的：读被答复前 leader 收齐了本任期的回声多数派；若请求
时 `commit_log` 已长过读索引，那多出的部分是某个**更高任期** `b` 的 leader 提交的（`b == t` 时
`term_commit[t] <= commit_index`，`b < t` 时 LCG + `term_log[b]` 的任期 ≤ b < t 与 `log[commit-1].term == t`
矛盾），`b` 的选举多数派 `term_voters[b]` 里每个节点任期 ≥ b > t（VoteLogsOk），不可能在任期 t 回声——
所以回声多数派与 `term_voters[b]` 不交，两个多数派必交（`lemma_quorums_meet`），矛盾。不变量
`ReadsBlocked` 把"阻塞项 b 的选民没有给这条及之后的读回过声（队列里的 acks、网络里 `read_ctx` 不为 0 的 AppendResponse 都算）"
带在每条挂起的读上；context 唯一性保证网络里没有属于旧一轮的回声。`ReadyReadsOk` 还给出读索引是
`commit_log` 里本任期的条目，这就是 follower 侧 `LLearnCommit` 所需的 `commit_info_ok`。分布式模型的
路由规则为此放宽一处：`ReadIndexResp` 的目的地由消息自带的 `origin` 决定（`routed_msg` / 组合定理的
`pkt_dst`），因为 leader 是在处理别人的回声时答复第三方的读。

**Verus / SMT 的实际痛点是多数派计数，不是算术**：为让 SMT 接受"这个集合的势 ≥ quorum"，专门做了
见证式计数引理（`lemma_replicator_count` 一套）；其他协议的门限计数会踩同一个坑。

## 5. 验证状态

| 时间 | 全 crate | 备注 |
|---|---|---|
| 第一轮后 | 1,256 项 0 错误 0 注记 | oracle 零修改通过 |
| 第三轮 + 拆分后（2026-09-08） | 1,743 项 | transpiler 集成测试（含 raft 重生成一致性）通过 |
| A4 后 | 1,832 项 | pinned 与 rolling 一致 |
| A5 后（2026-09-22） | 1,833 项 | 0 auto-trigger 注记；差分测试 32/32 |
| A8 spec 侧（2026-09-23） | 见 roadmap | LNextAtomic 26 分支；读安全定理 `ReadsLinearizable`；选主侧证明加 `lemma_produces_not_read` 一类的排除引理，两条归纳引理加 `rlimit(30)`（kind 分析多了四种） |
| A8 后（2026-09-23） | 1,970 项 | pinned 0.2026.08.02 与 rolling 0.2026.09.21 一致；0 auto-trigger 注记；差分测试 20/20（cfg 0–4，2 seeds × 2000 步） |
| A7-2 spec 侧（2026-09-22） | 见 roadmap | LNextAtomic 21 分支；两条 rlimit 处置：`lemma_follower_commit_prefix_advanced_heartbeat` 拆成两半；生成码 `CHandleAppendResponseMsg` 的 `new_match_index < MAX` 义务在消息枚举变大后 Z3 不再自动找到，经 `raft_transpile.toml` 给 `CHandleAppendResponse` 加冗余 `s.log@.len() < MAX` 让转译器在调用点注入 `s_mid@.log == s@.log`（转译器另修一处空字段模式 `{ , .. }` 的输出 bug） |
| spec 精简第四项后（2026-09-25） | 2,129 项 | pinned 0.2026.08.02 与 rolling 0.2026.09.21 一致；0 auto-trigger 注记；差分测试 112/112；rolling 上一处 rlimit：`lemma_new_ready_read` 拆出 `lemma_ready_read_committed`，后者只带它用到的五条不变量 |

行数标定（2026-09-09）：原子 spec 1,692 行（`raft.rs` 700 + `raft_refinement.rs` 515 +
`raft_composite.rs` 407 + `types.rs` 70）；方法层跨系统复用 2,579 行（`ghost_log.rs` 1,775 +
`ghost_log_compose.rs` 804）；分布式安全证明 9,867 行（`invariants.rs` 一个文件 2,607）；端口耦合层
1,805 行（`coupling.rs` + `compose_bridge.rs`）。那 9,867 行绝大部分在做一件事：Raft 的一致性是从很多
节点各自的局部动作里涌现出来的全局性质，必须构造归纳不变量并带 8 个 ghost 历史变量。

composite（transpiled）spec 保持"单 term 片段"：`LHandleMessage` 忽略 `entry_term`；oracle 引理对
AppendEntries 限定 `entry_term == term`，对 AppendResponse 限定 `term == current_term`。模型检查基线：
Raft 首个 blocker 变为消息域展开（8 字段 AppendEntries），`docs/model_checker_status.md` 与 fixture 同步。

## 6. 剩余缺口

- **Restart（崩溃重启）**：raft.tla 主干有（保留 currentTerm / votedFor / log，清空 volatile 状态），
  我们没有。对 tikv 是真实差距：raft-rs 的 `RaftLog::persisted`、`Storage` 的 hard_state 正是为此存在。
  补法是一个新动作加一条持久化边界不变量；安全证明的 term / vote 历史变量已具备，主要工作是
  commit_index 回退到 applied 的处理。未排期（roadmap 明确留在门外）。
- **同任期退位**：check_quorum 的 step-down 需要 `LAbdicate`（A7 第 4 项）。
- **类型口径**：id / index 在 spec 里是 `int`，`match_index` / `next_index` 是 `Map<u64,u64>`；
  A3 的 α 视图已定型为 rank 索引，统一口径未做。

## 7. A9-1 设计：单节点成员变更（2026-09-23 起）

先做单节点直接变更（raft-rs 的 `Changer::simple`：一次加或减一个 voter，不经 joint），joint consensus
排在 A9-2。设计目标只有一条：spec 是 raft-rs 语义的抽象，不是论文的。两处关键差别都按 raft-rs：

- **配置在"应用"时生效，不是在追加时**。raft-rs 的 `ProgressTracker` 只在宿主调用 `apply_conf_change`
  时切换，此前 quorum 一直按旧配置算，包括配置条目本身的提交。所以 spec 的配置是状态
  （`config`），由一个自发动作 `LApplyConfChange` 推进，不是日志的函数。
- **选举与提交都用已应用的配置**（论文用日志里最新的）。raft-rs 靠三条守卫保证这样仍然安全：
  leader 只在上一条配置应用之后才接受新的变更（`pending_conf_index <= applied`）；当选时把
  `pending_conf_index` 设为最后一条索引，等于要求本任期的空条目先提交（Ongaro 2015 对单节点变更
  的修正）；有已提交未应用的配置条目时不发起选举（`hup` 的 `has_unapplied_conf_changes`）。这三条
  都进 spec 守卫。

### 7.1 类型

| 项 | 改动 |
|---|---|
| `LConstants` | `servers` 改义为**全集** `0..N`（组合定理的索引空间，静态）；新增 `init_config ⊆ servers`（所有节点相同，非空）；删 `quorum_size`（多数派改为 `majority(config) = |config|/2 + 1`） |
| `LState` | 新增 `config: Set<int>`（已应用的 voter 集）、`conf_index: int`（已应用的那条配置条目的索引，0 = 初始配置） |
| `LLogEntry` | 新增 `change: LConfChange`，`enum LConfChange { NoChange, AddVoter{node}, RemoveVoter{node} }` |
| `AppendEntries` | 新增 `entry_change`（条目载荷随消息走） |

学习者（learner）先挡在门外：`AddLearnerNode` 不进门（B 行待记）。

### 7.2 动作

| 动作 | 守卫 | 效果 |
|---|---|---|
| `LProposeConfChange(change)`（新，自发） | leader；`change != NoChange`；`committed_at_current_term`（当选空条目已提交）；`conf_index` 之后没有配置条目（上一条已应用） | 追加 `{term, value: 0, change}` |
| `LApplyConfChange`（新，自发，任何角色） | 存在 `i`：`conf_index < i <= commit_index`，`log[i-1]` 是配置条目，且 `(conf_index, i)` 之间没有配置条目 | `config := apply_change(config, log[i-1].change)`，`conf_index := i` |
| `LTimeout` | 加：`my_id ∈ config`（promotable）；`(conf_index, commit_index]` 内没有配置条目（hup 守卫） | 不变 |
| `LBecomeLeader` / `LReceiveVoteAndBecomeLeader` | `votes_granted ∩ config` 是 `config` 的多数派（非 voter 的票记下但不计） | 不变 |
| `LAdvanceCommitIndex` | `replicator_count` 只数 `config` 里的节点（leader 自己不在 `config` 时不算） | 不变 |
| `LReadAnswer`（2026-09-25 前在 `LReadRequest` / `LReadRecvAck` 里） | `read_quorum_reached`：`acks ∩ config` 是 `config` 的多数派 | 不变 |
| `LClientRequest` | 不变 | 条目 `change = NoChange` |
| 其余 | 不变：投票不看成员（raft-rs 被移除的节点仍然投票）；`match_index` 可记全集任何节点 | — |

leader 把自己移除：raft-rs 不退位（`post_conf_change` 直接返回，`promotable = false`），之后第一次
`on_persist_entries` 走 `get_mut(self_id).unwrap()` 崩溃（findings.md 里记成 `maybe_commit`，实际
站点是 `on_persist_entries`）。spec 允许 `RemoveVoter{my_id}`，端口的验证器会在真实语义下标出这一行，
这是 A9-1 的第一个产出，处置（finding + 门）到时候定。

### 7.3 安全证明的改法

quorum 相交不再是常量论证。配置沿 `commit_log` 成链：`chain(k) = fold(init_config, commit_log.take(k))`
（只有配置条目起作用），相邻两个只差一个节点，所以**相邻配置的多数派必相交**；不相邻的不一定相交。
证明的核心引理 `lemma_commit_transfer(t, n, q, u)`（term t 的前 n 条被 quorum q 复制 ⟹ 任期 u > t 的
leader 日志含这前 n 条）现在按 q 的配置位置 b（提交时 leader 已应用的配置 `chain(j_b)`）和 u 的选举
配置位置 a（候选人当选时已应用的配置 `chain(j_a)`）分三种情况：

- |a − b| ≤ 1：直接相交，老论证不变（交点 w 的投票时日志快照含前 n 条）。
- a ≥ b + 2：候选人已应用 `j_a`，则已提交到 `j_a`；若 n ≤ j_a，它的已提交前缀（SCP）已含这 n 条，
  不需要 quorum；若 n > j_a，提交 n 的 leader 日志里有 `j_{b+1}, j_{b+2}`，与 leader 的"落后至多一步"
  （下面 L2）矛盾。
- a ≤ b − 2：`j_{a+1}` 是在 `chain(j_a)` 下提交的（L2），与 u 的选举 quorum 相交，于是候选人日志有
  `j_{a+1}`；`j_{a+2}` 在 `chain(j_{a+1})` 下提交，与 `chain(j_a)` 相邻，再相交，候选人日志有 `j_{a+2}`，
  与候选人的"落后至多一步"（L1）矛盾。

两条"落后至多一步"来自三条 raft-rs 守卫和一条新加的 spec 约束：

- **ConfCommitted**：任何日志里两条配置条目 `j1 < j2`，持有者的 `commit_index ≥ j1`；在途的
  AppendEntries 同样（它携带的条目若在 `j2` 之后，`leader_commit ≥ j1`）。成立的原因：`j2` 只在
  `j1` 应用之后才被提出（`pending_conf_index` 守卫），应用意味着提出者已提交 `j1`，而 raft-rs 的
  append 永远携带发送者的完整 commit（`m.commit = committed`）。**spec 因此把 `LSendAppendEntries` 的
  `leader_commit` 从"≤ commit_index 的任意值"收紧为"带条目时等于 commit_index"**——原来的宽松版本
  会让一个节点持有 `j2` 却不知道 `j1` 已提交，进而用两步之前的配置竞选，能构造出双 leader。
- **L1（候选人）**：当选时 `committed_confs_applied`（hup 守卫）加 ConfCommitted ⟹ 已应用位置 ≥ 日志里
  倒数第二条配置条目；即日志里至多一条配置条目在已应用配置之后。
- **L2（leader）**：当选时同 L1；之后只在上一条应用后才提出新的（`confs_applied`）；所以提交任何一条
  索引时，已应用位置 ≥ 该索引之前的倒数第二条配置条目。

ghost 历史相应改动（2026-09-24 定稿，与代码一致）：`term_config[T]` / `term_conf_index[T]`（当选时的配置和
位置）；`term_commit_config[T]` / `term_commit_conf_index[T]`（最近一次提交步时已应用的配置和位置，
`term_commit_quorum[T]` 是它的多数派）；**两套配置证书**，都在 leader 的 AdvanceCommit 步写入，内容相同
（写证书的任期、当时已应用的配置和位置、复制了该步 commit 位置的多数派、该步的 commit 位置）：

- `term_conf_certs[(T, j)]`：任期 T 的 leader **自己的 commit 第一次越过**配置条目 j 的那一步。配套的存在性
  子句：j 在 T 的提交记录之内 ⟹ 某个 ≤ T 的任期为 j 留了证书（leader 当选时继承的 commit 是更早任期做的）。
  提交转移的"选举落后两步"情形和"不能二次选举"用它：它给出一个 **≤ t 的任期**，归纳能在 u 上递减。
- `conf_certs[j]`：**全局 `commit_log` 第一次越过** j 的那一步。ReadIndex 用它：读请求入队时 j 已提交，
  写证书的多数派成员那时已经到了写证书的任期，不可能再在读请求的任期回声。`read_blocked` 的
  "不是 blocker 的投票者"相应推广为 `ack_ok`（也不在任何任期 > t、条目在快照之内的证书多数派里）。

为什么要两套：只按索引记"第一个提交者"，转移归纳拿不到"任期 ≤ t"（时间顺序 ≠ 任期顺序，stale leader
可以后提交）；只按任期记，读安全拿不到"读入队时证书已存在"。

证明结构上的教训（用 `--profile` 量过）：`prefix_eq`、`log_from_leaders`、`TermLogsWellFormed` 三者通过日志
下标项互相触发，任何把多条量化不变量堆进 requires 的引理即使正文平凡也会超 rlimit。解法是把不变量包折叠成
`#[verifier::opaque]` 的 `transfer_inv` / `election_inv` / `read_inv`（`cert_ok`、`cert_before` 同样 opaque），只在
叶子引理里 `reveal`，分派引理从不展开。选举安全 `ElectionSafety` 现在由 `LeadersOwnTermLogs` 直接导出，
invariants.rs 里按全集计票的旧论证（`LeaderHasQuorum` 与不相交投票集）删除；`TermVotersOk` 不再含
`|voters| ≥ N/2+1`；新增 `AllVotesAgree`（对选举之后投出的票，截断任期 ≤ 投票任期的非严格版本）和
`CandidatesFrozen` 的 `last_term(log) < term`。

### 7.4 端口

落地形态见 `../raftrs/port-audit.md` §6.7（静态配置，第一刀）与 §6.8（动态变更，第二刀，2026-09-24）。
要点：`apply_conf_change` 进验证区，在 `Raft::apply_conf_change` 里闭 `LApplyConfChange`（Tick 组：
`Set Config`、`Set ConfIndex`、按需 `Set MatchIndex`），随后 raft-rs 的 `post_conf_change`（commit /
广播 / 逐个探测）走已验证的 `maybe_commit` / `bcast_append` / `maybe_send_append`；`step_leader` 的
MsgPropose 对配置条目的检查（`check_conf_change_proposals`）进验证区，`append_entry` 对配置条目闭
`LProposeConfChange`；`hup` 的 `has_unapplied_conf_changes` 扫描给出 `timeout_ok` 的"无待应用的已提交
配置条目"；`Changer::simple` 保留受信契约（`simple_gated`），joint 两支门外；差分测试 cfg 5（随机单节点
加减）。视图：`config` = `idx_view(universe, prs.conf.voters.incoming)`，`conf_index` 是 ghost 影子
`conf_g`（raft-rs 只有 `pending_conf_index`）；日志视图 `log_view` 在 `universe` 上给配置条目取 rank。

spec 侧为端口改了一处（2026-09-24）：`LApplyConfChange` 的 `match_index` 不再原样保留，而是
`match_after_change`——被移出配置的节点、或**新**加入配置的节点在 leader 的复制表里被遗忘
（raft-rs `apply_conf` 删掉被移除节点的 Progress、给未跟踪的新节点建 matched = 0 的新 Progress，
V2 视图不记 0）；已在配置里的节点再"加"一次保持不变。表只会缩，安全证明的 `MatchIndexFromResponses`
归纳多一个 case（`log_induction_commit.rs`），其余不动。
