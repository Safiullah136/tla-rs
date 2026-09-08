# 原子 Raft spec 与 raft.tla 的对表清单

> Phase 0 验收文档，2026-09-06；A0.5 第二轮补记，2026-09-07；第三轮硬化与
> 2026-09-08 的拆分/清理后重写 §2–§3、§6（§1、§4 保留为历史记录，其中的动作名
> 是当时的名字：`LFollowerAppendEntriesAny` 等 `Any`/`To` 后缀已去掉，严格版
> 现带 `Strict` 后缀住在 raft_composite.rs）。
> 对象：`src/protocol/Raft/raft.rs`（17 个动作谓词）+ `raft_refinement.rs::LNextAtomic`
> （17 分支精化目标）。锚点：Ongaro 的 raft.tla（corpus 钉住的 `original.tla`）与
> Raft 论文 §5；A0.5 起的锚点是 raft-rs 的实际行为（闭合性透镜）。

## 1. Phase 0 硬化（本次补齐的三个洞）

| # | raft.tla 条目 | 我们的落点 | 说明 |
|---|---|---|---|
| 1 | RequestVote 的 UpToDate 检查（5.4.1） | `candidate_log_ok` guard，挂在 LNextAtomic 的 GrantVote 分支 | 此前仅 composite 层有 |
| 2 | AppendEntries 的 prev-log 一致性（5.3） | `prev_log_ok` + `append_pos_ok`，挂在 FollowerAppendEntries 分支 | 同上 |
| 3 | AppendEntriesResponse success=FALSE | 新原子动作 `LRejectAppendEntries`（第 12 分支）：状态不变，发失败响应 | 此前拒绝发送只存在于 composite 层，impl 静默丢弃 |

**架构注记（guard 挂在哪一层）**：guard 附着在 **LNextAtomic 的析取分支**上而非
效果谓词体内。语义等价于谓词级硬化（精化目标携带全部 guard）；这样选是因为
transpiler 生成码（raft_gen.rs）的 ensures 直接引用效果谓词——生成码按 provenance
规则不可手改，而其 requires 未携带 prev-log 条件（CGrantVote 的 requires 恰好已带
up-to-date，CFollowerAppendEntries 未带）。挂在精化目标层使生成码与 12k 行
refinement_proof 零触碰。将来 transpiler 管线重生成时可将 guard 下沉回谓词体。

**Impl 侧同步（ghost_log_exp.rs）**：handle_request_vote 增加 up-to-date 检查
（不合格者不投票；已闭合 StepDown 的路径不回滚——回滚已结账的段会破坏耦合，
这是硬化过程中验证器抓出的真实教训）；handle_append_entries 的三条拒绝路径
各闭合一个 LRejectAppendEntries（发失败响应，替代静默丢弃）；接受路径在变异前
捕获 prev-log/位置 guard。新增 `demo_certificate` 签发点（定理实例化）。

## 2. 逐动作对表（2026-09-08 现状）

| raft.tla | 我们 | 差别 |
|---|---|---|
| Timeout | `LTimeout` | raft.tla 自投票走消息，我们直接把自己放进 `votes_granted`（raft-rs 做法） |
| RequestVote / HandleRequestVoteRequest | `LTimeout` 发送、`LGrantVote` / `LRejectVote` | 授票一致；拒票我们无 guard（任何请求都可拒，B1：raft-rs 在本任期已知 leader 时拒票，raft.tla 无此理由；拒票永远安全）；我们的 RequestVote 多带 commit/commit_term（H3，供 `LCommitByVote`） |
| HandleRequestVoteResponse | `LReceiveVoteGranted` | raft.tla 还记 `votesResponded`，我们不记 |
| BecomeLeader | `LBecomeLeader` | raft.tla 初始化 nextIndex = Len+1、matchIndex = 0；我们置空 map（next_index 在 A3 是未标记的影子字段） |
| ClientRequest | `LClientRequest` | 一致；raft-rs 当选时追加的空条目也经此闭合（value_view 读空载荷） |
| AppendEntries（发送） | `LSendAppendEntries` | raft.tla 也是每条消息至多一个 entry；commit 上界 raft.tla 是 min(commit, lastEntry)，我们是 leader commit 加心跳的 acked 界（`heartbeat_commit_ok`），follower 侧再按载荷终点封顶，效果相同 |
| HandleAppendEntriesRequest | `LRejectAppendEntries` / `LFollowerAppendEntries` / `LFollowerHeartbeat` | raft.tla 冲突时每步截一条，我们一步截到 prev 再追加（`ae_log_after`，raft-rs 做法，截断只在 commit 之上：`truncate_ok`）；raft.tla 候选者收同任期 AE 先单独一步退 follower，我们折进动作 |
| HandleAppendEntriesResponse | `LHandleAppendResponse` / `LHandleAppendReject` | 成功路径一致（且只在 leader 当前任期计数，H8）；失败 raft.tla 是 max(next−1, 1)，我们允许 [1, len+1] 内任意目标（raft-rs 的 hint），是超集 |
| AdvanceCommitIndex | `LAdvanceCommitIndex` | 一致，含 quorum 复制 guard 与只提交本任期条目 |
| UpdateTerm | `LStepDown` | 一致；每个 handler 内部另折一份 `step_down_if_needed` |
| DropStaleResponse / DuplicateMessage / DropMessage | 无对应动作 | 网络是只增不减的集合，重复投递和丢包隐含在模型里，效果等价 |
| **Restart** | **无** | 未建模崩溃重启与持久化边界；对 tikv 是真实缺口，见 §6 |

我们多出、raft.tla 没有的动作（都是 raft-rs 行为，安全证明已覆盖）：`LCommitByVote`
（maybe_commit_by_vote）、`LFollowerStaleAppend`（`m.index < committed` 捷径）、
`LLoseElection`（多数拒票后同任期退位）、`LHandleAppendReject` 的 hint 回退。
（`LSendAppendEntriesAdvance`，replicate 态乐观推进 next，2026-09-08 退役：next_index
在 A3 是 ghost 影子，发送不动它。）

## 3. 有意的建模选择（与 raft.tla 的受控偏差，各有理由）

| 选择 | raft.tla | 我们 | 理由 |
|---|---|---|---|
| AppendEntries 载荷 | 至多一条 entry（SubSeq 到 min(Len, next)） | 单条（has_entry: bool） | 与 raft.tla 同粒度；raft-rs 的批量经配置门 `max_size_per_msg = 0` 对齐 |
| 日志冲突处理 | 每步截一条 | 一步截到 prev 再追加，且只在 commit_index 之上（H2） | raft-rs `maybe_append` 的粒度；安全证明按历史变量重建后不依赖只追加 |
| 重复投递的 AE | "already done" 分支 | `ae_log_after` 幂等（H1） | 等价 |
| follower 的 commit 更新 | `commitIndex' = m.mcommitIndex`（可能变小） | `ae_commit_after` / `heartbeat_commit_after`，永不回退 | raft-rs `commit_to` 语义；更保守 |
| 心跳 | 空 entries 的 AppendEntries | `LFollowerHeartbeat`：prev 0 的空 AE，发送侧 commit 受 acked 界 | raft-rs 的 MsgHeartbeat 视图；acked 界是安全所需（否则 follower 可提交未验证尾部） |
| 拒绝响应的 match_index | m_matchIndex = 0 | 0 | 一致 |
| 拒绝时的 term 更新 | UpdateTerm 独立动作先行 | `LStepDown` 独立动作 + handler 内折叠 | 两者皆为合法原子分解 |
| 网络模型 | 消息 bag（可丢/可重） | 分布式模型是只增集合；ghost-log 层按段计 sent_packets | 等价；raft-rs 阶段发射耦合于 msgs 入队处 |
| 成员变更/快照/ReadIndex/PreVote/Restart | raft.tla 扩展版本有前四者，主干有 Restart | 未建模（feature gate；Restart 见 §6） | 分期扩展；成员变更模型在 upstream tla-rs 现成 |

## 4. raft-rs 闭合性预审（A0.5 的工作输入，2026-09-06）

> 正式重跑版见 `raftrs-closability-preaudit.md`（2026-09-08，A3 施工图）；本节保留为
> 第一轮的记录。

判据："从 raft-rs 得到的 log 能否闭合到本 spec"。log 吸收**形状**（拆分/交错/
次序），绝不吸收**账面不等**——效果无动作可记或效果值不等，段闭不上。按此透镜
对 raft-rs 核心路径逐效果清点：

### 4.1 硬阻塞（第二轮 hardening 任务，Phase 0 同款手术）

| # | raft-rs 行为 | 闭不上的原因 | 修法 |
|---|---|---|---|
| 1 | 拒票发送（投票响应 reject=true） | 无动作认领该 Send | 新动作 `LRejectVote`（raft.tla voteGranted=FALSE） |
| 2 | 败选转身（多数拒票→同 term 退回 follower） | role 写入无动作（StepDown 需更高 term） | 新动作 `LLoseElection` |
| 3 | 批量 entries：N 条 entry 一条响应,拆 N 个单条动作则响应数差 N-1 | 响应账不等 | **配置门**：`max_size_per_msg = 0` 强制单条/消息（配置非改码,首投合法 gate;spec 批量化留扩展期） |
| 4 | next_index 乐观推进（replicate 状态发送即前移） | LSendAppendEntries 框定 next 不变,效果值不等 | 放宽 LSendAppendEntries 允许 next 推进（raft.tla 外的实现优化） |
| 5 | reject 回退用 reject_hint 跳跃 | LHandleAppendReject 只许减一,回退量不等 | 放宽为任意合法回退（backtrack 策略非安全内容） |

（4、5 为第二轮按"逐效果对账"透镜新挖出——功能覆盖透镜看不见它们，
故 A0.5 必须以本透镜正式重跑一遍全部核心路径。）

**落地（2026-09-07）**：

| # | 落点 | 状态 |
|---|---|---|
| 1 | `LRejectVote`（第 13 分支）：guard = 三种拒绝理由之一（term 过时 / 已投他人 / log 不够新），状态不变，发 granted=false 响应 | spec + 词汇表 + 标本三条拒票路径闭合 |
| 2 | `LLoseElection`（第 14 分支）：guard 仅 `role is Candidate`；效果 = role→Follower、votes_granted 清空；**has_voted/voted_for 保留**（同 term 退位若重置投票即允许双投） | spec + 词汇表 + 标本 handle_vote_response 拒票计数达 quorum 时闭合；计数器 `rejections` 为**未标记字段**（何时退位是实现策略，非 spec 内容） |
| 3 | 配置门：见 §4.4 | 条款已录，待移入 port audit 文档 |
| 4 | `LSendAppendEntriesAdvance`（第 15 分支）：guard/消息与严格版相同，效果多一项 next_index[f] := prev+2 | 另起新动作而非改旧动作——生成码 raft_gen.rs 的 ensures 引用严格版，改旧动作即触碰生成码；标本 leader 仍用严格版，新动作由 raft-rs 移植版首次闭合 |
| 5 | `LHandleAppendRejectTo`（第 16 分支）：new_next_index 任意，只要 1 ≤ nni ≤ log.len()+1 | 同上 |

oracle（composite→atomic）与 refinement_proof 零修改：LNextAtomic 只增析取分支，
旧证明的见证仍然成立。

### 4.2 汇率题（契约②视图设计后可闭）

- 心跳 ↦ 空 AppendEntries 视图（prev=0 平凡过 prev_log_ok,commit 公式兼容;
  HeartbeatResponse ↦ AppendResponse;leader 收响应无标记效果=stutter）；
- 广播 N↦1：ghost Send 记语义广播一条,发射耦合改"wire 队列 = expand(语义发送)"；
- 载荷 bytes ↦ int：首投 harness 限定 u64 载荷 + 解码视图（根治=value 类型加宽,
  与 upstream LLogValue 枚举化同向,扩展期合并时一并）；
- 多余 wire 字段（reject_hint 等）：视图合法遗忘。

### 4.3 已可闭合（零修改）

becomeLeader 的 no-op entry ↦ `BecomeLeader ; ClientRequest(noop)` 两段分解
（编码约定,log 吸收分解是本行）。

### 4.4 配置门条款（首投 raft-rs 的合法 gate，配置非改码）

| 配置 | 值 | 理由 |
|---|---|---|
| `max_size_per_msg` | 0 | 单 entry/消息，使 AppendEntries 与 spec 的单条载荷一一对应（§4.1 #3）；spec 批量化留扩展期 |
| `pre_vote` | false | 首投不建模 prevote；差分测试时原版同配置 |
| `check_quorum` | false | lease/时钟类行为出界（§6 非目标） |

本表已迁入 `raftrs-port-audit.md` §3.3（2026-09-07），以该处为准；此处保留摘要。

## 4.5 安全证明改挂 LNextAtomic（atomic-safety 分支，2026-09-07）

**问题**：refinement_proof/ 的安全定理（分布式行为精化单点 committed-log 状态机）
原来对 composite LNext 证；ghost-log 精化目标是 LNextAtomic；raft_refinement.rs 的
oracle 方向是 composite ⟹ atomic，无法把安全性传给实现。原子层比 composite 多出的
5 个分支（RejectAppendEntries、RejectVote、LoseElection、SendAppendEntriesAdvance、
HandleAppendRejectTo）从未被任何安全证明覆盖。

**做法**：`state_machine.rs::RaftActionProduces` 的服务器步改为 16 个原子分支；
消息触发的动作经新谓词 `RaftMessageAction` 把参数绑到收到的消息载荷（与
`ghost_log::label_compatible` 同构）；证明套件里 `LNext` 全部换成 `LNextAtomic`。
10.6k 行不变量证明只有 5 个引理需要改，全是"陈述里直接写了 LHandleMessage"的模式。

**过程中暴露的两个原子 spec 洞**（composite 靠控制流/构造封住，原子谓词裸露）：

| # | 洞 | raft.tla | 修法（LNextAtomic 分支级 guard，三处同步） |
|---|---|---|---|
| A | LReceiveVoteGranted 不检查 vote_term == current_term，可计旧 term 的票 | HandleRequestVoteResponse 要求 m.mterm = currentTerm | `&& vt == s.current_term` |
| B | LHandleAppendResponse/Reject/RejectTo 的 u64 参数 (follower, new_match_index) 与响应字段 (resp_follower, resp_match_index) 无绑定，leader 可记任意 match_index | 参数直接取自消息 | `&& f as int == rf && nmi as int == rmi` |

两个洞都是安全相关：A 直击 ElectionSafety，B 直击 MatchIndexImpliesLogAgreement
进而 StateMachineSafety。它们在 A0.5 之前就存在，此前被 oracle 方向掩盖。

**未挂 guard 的偏差**：composite 的 LHandleAppendResponseMsg 不拒绝旧 term 的
AppendResponse（raft.tla 拒绝）；本 spec 无截断，旧 term 的 match 仍有效，安全证明
本就覆盖该情形，故原子层不加 term guard 以保持 oracle 成立。

**验证**：refinement_proof 全套 + oracle + ghost_log + 标本 243 项 0 错误。

**链条现状**：实现 ⟹(ghost_log) LNextAtomic 单机轨迹；LNextAtomic 集群 ⟹(refinement.rs)
单点状态机。**尚缺的一环**：把各节点的 ghost log 轨迹加网络组合成 RaftDistributedNext
行为（Recv(m) ↦ 网络中存在该包），这是一个独立的组合定理，未做。

### 4.6 第三轮硬化清单（A3 起手，2026-09-07）

A3 逐效果对账 raft-rs 的核心路径（选主 + 复制 + 提交，§3.3 配置门下）后，log 层
闭不上的效果如下。判据同 §4.1："log 吸收形状，不吸收账面不等"。**H1/H2 是主项**：
spec 现行的"无截断、只尾部追加"简化（§3）与 raft-rs 的 follower 不相容，且在门控配置
下**可达**（每次换主都会产生冲突尾部；每次重传都会产生重复条目）。

| # | raft-rs 行为 | 闭不上的原因 | 可达性 | 修法 |
|---|---|---|---|---|
| H1 | `maybe_append`：条目已存在且 term 相同（`find_conflict == 0`），不改日志，回 success，match = idx + len | spec 要求 `append_pos_ok`（prev == log.len），否则走 `LRejectAppendEntries`（success=false）；账面不等 | 重复投递、乱序即触发 | 新原子动作 `LFollowerAppendEntriesDup`：guard `prev_log_ok ∧ log[prev].term == ae_term`，日志不变，commit 按 FollowerAppendEntries 公式，响应 success/match=prev+1。安全性平凡（日志不变） |
| H2 | `maybe_append`：prev 匹配但 `log[prev+1].term ≠ ae_term` → `truncate_and_append`（截断未提交尾部后追加；`conflict ≤ committed` 则 fatal） | spec 无截断动作 | 每次 leader 更换后的第一条追加 | 新原子动作 `LFollowerAppendEntriesTruncate`：guard `prev_log_ok ∧ prev < log.len ∧ log[prev].term ≠ ae_term ∧ prev ≥ commit_index`；`s_.log = log.take(prev).push(entry)`。**安全证明需扩展**：LogMatching / StateMachineSafety 在截断下的保持（经典论证：被截断的条目均未提交，由 guard `prev ≥ commit_index` 保证）。这是第三轮的主要工作量 |
| H3 | `maybe_commit_by_vote`：拒票时若本地 `term(m.commit) == m.commit_term` 则 commit 推到 `m.commit` | commit 写入无动作认领 | 任何配置下可达（candidate 拉票总带 commit 信息） | 新动作 `LCommitByVote`；需 RequestVote 消息增加 `commit, commit_term` 字段（`LTimeout` 被 transpile → raft_gen 重生成）；安全证明需消息不变量"RequestVote 的 commit 信息指向已提交前缀" |
| H4 | `handle_append_entries` 捷径：`m.index < committed` 时不查日志匹配，直接回 success，match = committed | 响应值与 `LFollowerAppendEntries`（match = prev+len）不等 | 同 term 的过期/重复 AppendEntries | 新动作 `LFollowerStaleAppend`：guard `ae_term == current_term ∧ prev < commit_index`，状态不变，响应 match = commit_index。安全证明需"已提交前缀与 leader 日志一致"（Leader Completeness 推论） |
| H5 | RequestVoteResponse 不携带 `voter_last_log_index/term` | spec 消息多两个字段（raft.tla 中亦为 debug 用 `mlog`） | — | 端口侧：发射耦合用投影（去掉两字段）比较；组合定理需按投影等价陈述。根治：从 spec 消息删去两字段（`LGrantVote`/`LRejectVote` 被 transpile → 重生成） |
| H6 | 自发动作在消息组内发生：`bcast_append`/`send_append_aggressively`/当选后追加空条目都由收到消息触发 | `label_compatible` 把 SendAppendEntries*/AdvanceCommitIndex/ClientRequest 绑死在 Tick | 每次 AppendResponse 处理 | `ghost_log.rs`：自发动作对任意触发者兼容（它们没有消息派生参数；值由 coupling 钉住）。只改 log 层，不改 spec |

**A3 的处理顺序**：H6 立即改（log 层）；H1/H2 作为 spec 硬化第三轮的主体，在 follower
追加路径插桩前完成；H3/H4 先按"欠账申报"处理（对应分支标注 deferred，不闭合），
待 H1/H2 的安全证明框架就位后一并做；H5 先投影，根治随 upstream 合并时一起。

**第三轮落地（2026-09-08）**：H1–H6 全部做完，外加过程中挖出的 H7（新 leader 复制旧 term
条目，消息需携带 entry_term）和 H8（旧 term 的 AppendResponse 必须丢弃，截断下否则不安全），
以及旧 spec 本就存在的两处不安全点（心跳 commit 无上界；无条目 AppendEntries 在 prev>0 处按
`min(commit, len)` 提交）。消息类型改为与 raft-rs 双射，LNextAtomic 16→20 分支，安全证明按
历史变量架构重建（原 13 处 `assume` 全部消除）。细节与不变量清单见 `spec-hardening-r3.md`。

**A3 已落地的 α 层**（2026-09-07，`src/ports/raftrs/alpha.rs`、raft_log.rs、storage.rs、
log_unstable.rs）：
- Storage trait 增加内容模型 `spec_entry_term/spec_entry_data(idx)`，`entries`/`term`
  的契约与之挂钩；MemStorage 实现并证明（`append` 的功能后置：前缀保留 + 新条目）。
- `RaftLog::log_view()`：按 raft-rs 的查找规则（unstable 窗口优先、其余在 store）把
  1..=last_index 折叠成 `Seq<LLogEntry>`；`spec_match_term`、`uncompacted()`（门：first == 1、
  无快照）、`persisted_window_matches()`（宿主契约：store 持有 unstable 窗口）。
- RaftLog wf 新增：`snapshot is None ⟹ offset ≤ store.last + 1`；空窗口 ⟹ `offset == store.last + 1`；
  `committed ≤ last_index`。`stable_entries` 因此要求宿主已持久化窗口——这就是
  `RawNode::persist_contract()`（`advance*` 的前置条件，组合点合同的第一条）。
- 功能后置：`term`/`match_term`/`find_conflict`/`append`/`maybe_append`（三种结果：
  拒绝 / 重复 / 冲突截断，即 H1/H2 在实现侧的精确形状）/`commit_to`/`maybe_commit`/
  `stable_entries`/`slice`/`entries`/`commit_info`。

## 5. 验证状态

Phase 0 硬化后全 crate 门：**1,256 项验证，0 错误，0 auto-trigger 注记**（钉住版
0.2026.08.02）。oracle 引理（composite→atomic）零修改通过——guard 事实
本就在 composite 的分支条件里。

2026-09-08 拆分与清理后：**1,743 项验证，0 错误，0 注记**；oracle 改证严格步 ⇒
通用步（`oracle_domain` 加 entry_term == term 与回退目标在 [1, len+1] 两条域限制，
主定理前提 `0 <= commit_index <= log.len()`）。

## 6. 剩余缺口

- **Restart（崩溃重启）**：raft.tla 主干有（保留 currentTerm/votedFor/log，清空
  volatile 状态），我们没有。对 tikv 是真实差距：raft-rs 的 `RaftLog::persisted`、
  `Storage` 的 hard_state 正是为此存在。补法是一个新动作加一条持久化边界不变量；
  安全证明的 term/vote 历史变量已具备，主要工作是 commit_index 回退到 applied 的处理。
  尚未排期。
- 类型口径：id/index 在 spec 里是 `int`，`match_index`/`next_index` 是 `Map<u64,u64>`；
  等 A3 的 α 视图定型后再决定往哪边统一（roadmap Phase 2 第 4 项）。
