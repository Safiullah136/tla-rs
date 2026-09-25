# raft-rs 路线：主张、进度、剩余排期

> 2026-09-06 立项，2026-09-22 重写为"进度 + 剩余排期"。已完成阶段的过程记录已删，结论在各自
> 的账本里（见 `../README.md` §2 的表）。编号只用 A 线。

## 0. 主张与工件结构

**项目成功判据（用户裁定，2026-09-06）**：Verus 版 raft-rs **完整证明** + 与 raft-rs **性能同档**
+ **可 plugin 进 tikv**。运行时校验器（③b）不做。

首投主张，两件套：

```
③c: 【移植版】被证明精化社区 Raft spec 的核心片段     ← 全强度证明
桥:  移植保真审计(静态 diff 记账 + 动态差分测试)      ← 论证移植版与原版是同一个实现
```

终局主张（依赖 A9–A10）：功能覆盖达 tikv 所需后，经适配壳替换 tikv 内的 raft-rs 并通过
tikv 级压测。

**移植 ≠ 重写**：结构、分解、调用图、语句顺序原样保留，仅在 Verus 子集拒收处做语义等价的
机械变换。两笔 diff 分开记账：diff-1（移植差，原码 → 可编译版，零 ghost）、diff-2（插桩差，
纯加行）。账本在 `port-audit.md`。

**两刀减压**（scope 声明）：

1. **发送 = 入队**：观察边界定在 `r.msgs` 入队处；队列到网线归 spec 的异步网络模型。
2. **无崩溃范围**：spec 无 crash 模型 ⟹ 持久化时机不可观察 ⟹ HardState 落盘推迟不构成跨调用债。
   crash-cut / 持久化时序是明确的 future work（Perennial 方向）。

## 1. 进度

| 阶段 | 内容 | 状态 | 关键数字 |
|---|---|---|---|
| A0 | spec 硬化三轮 + 安全证明重建（无 assume） | 完成 2026-09-08 | LNextAtomic 20 → 18 分支；证明 9,867 行 |
| A1 | 移植编译 | 完成 2026-09-07 | 20 模块 10,001 行，逐字保留 98% |
| A2 | exec 义务清零 | 完成 2026-09-07 | 1742 项 0 错误；逐字保留 91%（新增行几乎全是规约） |
| A3 | 插桩与耦合，17 动作闭合 | 完成 2026-09-08 | 耦合层 1,805 行；差分测试 80/80；端口比原版快 16–23% |
| A4 | 组合定理 | 完成 2026-09-08 | `theorem_compose_safety`：因果调度 ⇒ RaftSafetyInvariant |
| A5 | panic-freedom + 见证 | 完成 2026-09-22 | 1833 项 0 错误；受信残留 2 处；验证器标出 7 处、见证 2 处 |
| A6 | 宿主 + 账本定稿 | **完成 2026-09-23** | 五进程 TCP 宿主 5 节点 20 s 五份日志相同；diff-2 lint 进 CI（0 处未登记改写）；负担实测 `port-audit.md` §10 |
| A7 | **完成 2026-09-22**（五项：门外消息放宽、pre-vote + priority、group commit、转发 / transfer / check_quorum、batching；`batch_append` 与 `skip_bcast_commit` 留门外） | 验证器标出 3 处（#511、高任期 PreVote 的 commit-by-vote、对低任期 leader 的应答），账在 `port-audit.md` §6.2 |
| A8 | ReadIndex（Safe 模式，强的一档：证线性一致读） | **完成 2026-09-23** | spec 加 4 动作 3 消息，读安全定理 `ReadsLinearizable`；`read_only.rs` 六个方法进验证区；差分测试 cfg 4；B31–B33 |
| A9 | 成员变更 + learner | **A9-1 单节点变更完成两刀**（2026-09-23 起，分支 `a9-1-membership`）：spec、组合、安全证明（两套证书、无 assume）闭合 2026-09-24；端口第一刀（静态配置接进耦合层、LoadConfig 段）`port-audit.md` §6.7，第二刀（提案 / apply / hup 守卫进 ghost log，diff cfg 5）§6.8；余：读 quorum 重判、leader 自移除、A9-2 joint、learner | |
| A10 | 快照 | 待做 | |

A5 的顺序原则（用户，2026-09-22）记在这里，因为后面每期都用：**发现归验证器，测试只是见证**。
演绎验证给出"此站点需要前提 X，否则 panic"；¬X 是否可达，要么从周围逻辑证出（不是 bug），要么证不出
（候选）；候选变确认需要一个见证执行，只能人写测试。所以顺序必须是验证器先标出站点，再写测试。
放宽我们自加的 gate 不变量去"逼"验证器标站点（自我移除探针）不算：可达性仍要靠门外语义判断，
等于把后面阶段的结论提前臆造一遍；`maybe_commit` 的 unwrap 因此留到 A9。

## 2. 当前范围与它的含义

门内 = raft-rs 默认配置下的选主、复制、提交，单一静态配置（配置门表在 `port-audit.md` §3.3，
那张表每开一项少一行，是覆盖率的进度条）。门外的功能不是"没插 log"这么简单，分三种：

1. 代码在验证区内但被 gate 判成死路（pre-vote、priority、转发、transfer、group commit 的分支）：
   验证器手握矛盾前提，义务平凡成立。开门 = 放开前提，refinement 义务和 panic 义务自动出现。
2. 函数体整个 `external_body`，只有契约（raft.rs 24 处：快照 6、ReadIndex 1、confchange 3、
   group commit 3、transfer 1、batch 1、inflight 调优 3、构造与包装若干；read_only.rs 6 处）：
   要把函数体放进验证区，从零清 exec 义务再插桩。
3. 整个模块没进 `verus!`（confchange/）：A9 的事。

门内是 etcd 翻译的主干，是 raft-rs 里最不可能有 safety bug 的部分（Specula 在此几亿状态零发现）。
当前结论是"raft-rs 的 Raft 核心 refine 了 Raft"，是完整性结论，不是找 bug 的结论；找 bug 的机会在门外。

## 3. 剩余排期

排序原则：先做给后面所有事当乘数的；先做便宜且独立的；动地基的单独成一期。

### A6：可运行宿主 + 账本定稿（1–2 周）

| 事项 | 估计 | 说明 |
|---|---|---|
| 可运行宿主——**✅ 2026-09-23** | 半天（实耗） | `scripts/bench/raftrs/host{.rs,_common.rs,.sh}`：每节点一进程、TCP 传输、自写编码、持久化后再发送、应用日志比对；`port-audit.md` §11 |
| diff-2 lint 脚本——**✅ 2026-09-23** | 半天（实耗） | `scripts/port_diff2_lint.py`，CI Lint job；清点出 7 处漏标签的改写并补标签，现为 0；`port-audit.md` §7 |
| 审计报告定稿 + 负担实测账——**✅ 2026-09-23** | 半天（实耗） | `port-audit.md` §10：各层行数、插入行的三类拆分（记录 219 / 契约 1,061 / 证明 1,298）、机械 ≈4,150 对内核 ≈3,475、验证时间、人时 |
| ~~上游 issue~~ | — | **不开**（用户裁决 2026-09-22）：发现只在 `findings.md` 自行记录，不向上游报告 |

### A7：便宜的门外扩展（3–4 周）

每项只碰 handler 局部证明，不动 `c_bound` / `rank` 地基。三层分工：原子 spec、耦合层
（`coupling.rs` + raft.rs 里的 ghost 调用）、方法层（`ghost_log.rs` / 组合定理）、安全证明。

| # | 事项 | 估计 | spec | 耦合层 | 方法层 | 安全证明 | 要点 |
|---|---|---|---|---|---|---|---|
| 1 | **门外消息放宽**（前置，三项共用）——**✅ 2026-09-22**：`wire_ok` 改为只约束建模类型（`wire_msg_ok`），`step` 的 Recv 组按建模类型开；组合定理无需改动（网络只由 log 的 Send 构造） | 半天（实耗） | 不动 | 改 | 不动 | 不动 | `wire_ok` / E1 现在要求队列里每条消息都是建模类型；开门后 pre-vote 的两种消息、转发的 MsgPropose、MsgTransferLeader、MsgTimeoutNow 会出现在队列里。把 E1 放宽到允许"零语义消息"的 wire 消息（BR1 的 k = 0），组合定理的网络视图把它们丢掉 |
| 2 | **pre-vote + priority**——**✅ 2026-09-22**：三处预告的标出全部出现（账见 `port-audit.md` §6.2）；#511 → B25，高任期 commit-by-vote → B26（spec 不放宽：放宽会拆掉 H4 捷径的论证），低任期 leader 的应答 → 视图 + `LRejectAppendEntries` 第四守卫 | 2 天（实耗；原估 3–5 天） | **改**：两个消息类型 + 三个不改状态的动作（`../spec/raft-spec.md` §1 的更正） | 改 | 改：标签、E1、广播包 | 补三支（只多一种包） | 原判断"纯 stutter"错了：高任期的拒绝响应让 pre-candidate 真的 step down（LStepDown 绑定在收到的包上），且 raft-rs 的 `maybe_commit_by_vote` 也消费 pre-vote 消息的 commit 位置；两者都要求模型看见这些消息。α 把 PreCandidate 映成 Follower；priority 只让拒票更多（B1）。预期验证器标出：#511（term 0 拒低优先级 PreVote ⇒ 响应 term 0 ⇒ `send()` 断言）、`(check_quorum ∨ pre_vote)` 下对低任期 leader 回 AppendResponse 的路径（spec 无此发送）、对高任期 PreVote 的 commit-by-vote（`vote_term ≤ current_term` 守卫）——三处都是"验证器先说话"的样本 |
| 3 | **group commit**——**✅ 2026-09-22**：prove（tikv 扩展被证安全，账见 `port-audit.md` §6.3）；B27 = `group_id > 0` 的 API 契约 | 半天（实耗；原估 2–3 天） | 不动 | 改：一条引理（如预期） | — | 不动 | `maximal_committed_index` 的 `use_group_commit` 分支取 `min(m.index, quorum_index)`，不大于多数派位置，应仍满足 LAdvanceCommitIndex 的守卫；在 A3 的多数派见证引理旁边补一条。tikv 特有、决定提交位置，prove-or-find 最好的靶子：证出来是"tikv 扩展被证安全"，证不出来是候选 bug |
| 4 | **转发 / leader transfer / check_quorum**——**✅ 2026-09-22**：`LAbdicate` 加入 spec 与安全证明（invariants.rs 逐支自动过），B28 / B29 两条边界，账见 `port-audit.md` §6.4 | 1 天（实耗；原估 3–5 天） | **check_quorum 要加一个动作** | 改 | — | **补一支** | 转发 = follower stutter + leader 的 LClientRequest；transfer = leader 发 TimeoutNow 时 stutter、目标节点立刻 LTimeout（`CAMPAIGN_TRANSFER`）。check_quorum 的 step-down 是 leader 在**同任期**转 follower，spec 里没有（`LLoseElection` 要 Candidate，`LStepDown` 要更高任期），需加 `LAbdicate` 并在安全证明里补这一支（同任期不可能再选出 leader，不变量不受影响）。check_quorum 的时钟语义本身不证 |
| 5 | **batching**——**✅ 2026-09-22**：BR1 + BR2 完成（`max_size_per_msg` 进门；spec / 方法层 / 安全证明零改动）；BR3 不做，`batch_append` 留门外（B30：`try_batching` 会产生 spec 没有的包形状，上游无害，见证已记），账见 `port-audit.md` §6.5 | 1 天（实耗；原估 1–2 周） | 不动 | 改 | 改得多 | 不动 | gate 与真实部署最大的差距（tikv 用 1MB）。规则见下 |

**batching 的三条方法层规则（BR1–BR3，2026-09-08 定）**。spec 保持单条目（与 raft.tla 一致），
一条 wire 消息带 k 条 entry 就是同一个原子动作连续执行 k 次：

- **BR1 捆包视图**：一条 wire 消息 ↔ k 条语义消息（`msg_view` 从函数变关系；k = 0 也允许，
  即门外消息）。E1 推广为"一条 wire 消息对应一捆语义 Send"；发送侧 `append_send_ok` 从
  "至多一条"改成"自 prev+1 起连续一段"，`ghost_emit` 一条消息记 k 段。
- **BR2 ghost 分解**：一次 exec 写 ↔ k 个 spec 动作。follower 的 `maybe_append` 只写两次（一次
  `truncate_and_append`、一次 `commit_to`），ghost log 推 k 组
  `(Recv_i, Set(RaftLog, 前 i 条), Set(CommitIndex, min(lc, prev+i)), Send(resp_i), Close_i)`；
  中间视图纯 ghost，只在出口要求 `coupled`；前 k−1 个响应 0 份 wire 拷贝；prev 不匹配时第一条
  Recv 关 `LRejectAppendEntries`，其余回滚。健全性：trace 由逐个验证的 Close 构成，故是 spec
  执行；exec 状态只在出口被要求等于 replay。`lemma_follower_append_action` 变成对 k 的归纳。
- **BR3 修改即重发**：`try_batching` 会改写队列里已记过 Send 的 `MsgAppend`。合并时刻按当前状态
  重记一捆 Send（此时每条都是合法 `LSendAppendEntries`），旧 Send 留在 log、0 份拷贝；`wire_ok`
  改为"队列里每条 wire 消息的每个组件在 log 里有 Send"。

三条都不触发 swap。判据不是写的顺序，是**中间有没有可观察点**：纯写交错可以全部推到出口对账
（BR2）；只有写交错的中间夹了发消息，Send 的位置被钉死、ghost 条目必须挪位置时才需要 swap 和
mover 论证。raft-rs 的响应只在段尾发一条，所以不需要；做 BR2 时要先确认这一点没被 `try_batching`
破坏（BR3 用重记而不是挪动，正是为此）。预期成本：耦合层 + 两条引理的归纳化，raft-rs 代码零改动；
`step_pre` 的 B6 / B15 相应放宽为"连续一段"。

### A8：ReadIndex（1–2 周）——✅ 2026-09-23，强的一档

做了什么：spec 加 `LReadRequest` / `LSendReadProbe` / `LReadAck` / `LReadRecvAck` 与 `ReadProbe` /
`ReadAck` / `ReadIndexResp`（`spec/raft-spec.md` §1 末、§4），LNextAtomic 22 → 26；分布式模型加三个
ghost 历史（`read_snaps` / `read_blocker` / `ready_reads`），证 `ReadsLinearizable`：leader 交出的每个读索引
不小于请求到达时全集群已提交的长度（"applied 追上 commit 再读"仍是宿主义务，spec 不建模 applied）。
端口：`read_only.rs` 的六个方法进验证区（`VecDeque` 用 vstd 规约，`HashMap<Vec<u8>, _>` 靠一条 T7 公理
"`Vec<u8>` 服从 vstd 的 key model"），心跳/应答的 context 按 BR1 的捆包视图读作第 1 分量，`ReadOnly`
的队列按 V4 视图耦合到 `pending_reads`，已答复的 context 是 ghost 影子 `served_g`；`has_quorum` 的规约
改成 iff（多数派计数循环改成快照循环）；`MsgReadIndex` / `MsgReadIndexResp` 出门。边界：B31（context
一任期一次，调用方前置）、B32（context 非空）、B33（LeaseBased 出界）。差分测试加 cfg 4（随机
`read_index`，Ready 里打印 read_states）。账在 `port-audit.md` §6.6。

不做：lease read（时钟）；`apply_conf_change` 里的读队列收尾随 A9。

### A9：成员变更 + learner（3–5 周）

最贵也最有风险：`servers` 从常量变状态，quorum 守卫变联合，`c_bound` 重写；**A4 的 `rank`
索引空间假设静态 voter 集，须重设计为静态全集上的动态子集**（`WellFormedRaftDistributed` 的
`servers == range(0,N)` 要改）；spec 可从 upstream tla-rs 拿，安全证明要扩到动态配置；confchange/
两个模块进 `verus!`。learner 捆在这里（它本来就是成员变更的一步），gate 的 `progress.dom() == voters`
放宽为 `voters ⊆ progress.dom()`。`maybe_commit` 的 `get_mut(self_id).unwrap()`（与 Specula #3 成链）
在这里由验证器在真实语义下标出，是本期第一个产出。

**上游成员变更 spec 的核查（2026-09-23）**：上游 tla-rs（2b35fd8b，PR #2）有 joint consensus 的 spec
（`protocol/Raft/membership.rs` 367 行 + `raft.rs` 的 `LAppendConfigurationEntry` / `*WithMembership`）和
证明（`refinement_proof/reconfiguration.rs` 4,351 行 + `invariants.rs` 增 9k 行）。证明是闭合的：
`protocol/Raft/` 下无 `assume` / `admit` / `external_body`；从顶层归纳引理可达 103 条引理、4,639 行，
没有一条把两个显式假设（`CertifiedBoundaryTransfersToVotedLeader`、`LegacyCertificatesAreFixedMajorityCommitted`）
写进 requires（带它们的 19 条在退役的静态多数派链上，顶层不调用）；pinned 0.2026.08.02 加 `--rlimit 220`
全部模块通过（343 项，其中 invariants 215、reconfiguration 92）。定理仍是"committed log 前缀单调"，全集
`0..N` 固定、成员是动态子集——与 A4 的 `rank` 索引空间一致，**组合定理的地基不必推翻**。但不能直接插：
它是 A0.5 硬化前的谱系（无截断、无心跳 / 拒票 / 按投票提交 / pre-vote / ReadIndex），主链 12 条引理依赖
`LogAppendOnly`；语义与 raft-rs 有四处差：无单节点直接变更（`Changer::simple`，Stable→Stable'），
无 learner，无 `auto_leave`，选举 quorum 用日志里最新配置而 raft-rs 用已应用（applied）配置（提交侧一致：
配置条目本身按旧配置提交，commit 停在配置条目）。A9 的做法：搬它的 phase 框架、quorum 谓词、
一次一个变更 / commit 停在配置条目的守卫和三个 ghost 证书的思路，进我们的截断日志模型重证，再补上
raft-rs 的四处语义。

**A9 拆两步（2026-09-23 定）**：A9-1 单节点直接变更（`Changer::simple`，raft-rs 默认路径，候选 bug 所在），
A9-2 joint consensus（进入 / 退出 / `auto_leave`，上游证明作模板）。两步共用地基：配置作为状态在
应用时生效、全集上的动态子集、`pending_conf_index` 的一次一个变更、每索引一份提交证书。A9-1 期间
joint 走配置门（`enter_joint()` 为 None 才进门）。设计在 `spec/raft-spec.md` §7。

排在 A8 之后是权衡过的：它改地基，早做能让后面的证明一次到位；但它也是最大的不确定项，先把独立的
都收进来，即使超期，前面的成果不受影响。

**A9-2 之前：spec 精简抽象，保持能做 model checking 的形状（2026-09-24 定，排在 A9-1 之后、下面两项之前做）。**

范围更正（2026-09-24，用户）：**不真的跑 model checking**，也不搭 TLA+ 生成 / CI 流程；只精简 spec、保持抽象，
由人工评审判断每个动作是否写成了 model checker 能处理的形状（有限、局部、不依赖实现细节的守卫和数据）。下面
做法里的第 2 步按此理解。

- 原则（方法论要求）：spec 描述协议，不迎合某个实现。raft-rs 的写法细节放在代码一侧，用视图、ghost 状态、
  "什么都没发生"、一对多分解这些手段消化；必须被 spec 允许的 raft-rs 行为，用更一般的动作覆盖，而不是给每个
  实现细节单开一个动作。整份 spec 要能交给 model checker 在小规模上跑安全性质。
- 现状：spec 有 28 个动作（raft.tla 约十个），不少直接对应 raft-rs 的具体写法（旧日志捷径、靠投票推进 commit、
  心跳单独成动作、读请求队列照搬 `read_only.rs` 等）。其中 13 个标着"只作为 refinement 目标，不转译"，现有的
  model checking 流程覆盖不到；`src/tla+/Raft/Raft.tla` 是很早生成的，只有 9 个动作。
- 做法：
  1. 逐个动作分类：删掉（交给代码一侧）、合并成一般动作、保留。起点是已知不必要的几项：B26 的 term 条件、
     pre-vote 三个动作（只需要它们的后果：看到更高 term 的拒绝回复时下台、靠拒绝回复推进 commit）、读请求的
     细粒度建模（队列、应答者集合、已答 context 集合）、`LoadConfig`（初始配置可直接放进初始状态）、
     "leader 删掉自己后仍是 leader"（port 版代码已用 B35 挡掉）、`LoseElection` 与 `LAbdicate`（候选人同 term
     退回 follower、leader 同 term 下台，可合成一个一般的"任何节点随时可以不改 term 变回 follower"——放弃
     领导权或竞选永远安全）。合并的例子：推进 commit 的几个专门动作
     （心跳、追加日志、投票消息、读请求回复）合成一个"有证据表明某位置已提交、且自己日志对得上，就可以推进"。
  2. ~~让整份 spec 可以 model check：所有动作纳入 TLA+ 生成，配小规模配置跑通安全性质，接进 CI~~ ——改为
     人工评审：每个动作的状态、消息和守卫都能在小规模有限配置下展开，不含只对某个实现有意义的数据结构。
  3. 保持 refinement 通过：代码一侧的对应关系（coupling）和安全证明跟着调整；主要工作量在这里。
- 第一个具体设计：pre-vote 的最小支持（2026-09-24 定）。pre-vote 本身不改 spec 关心的状态（变成
  pre-candidate、发请求、同意、租期内忽略，都是"什么都没发生"；拿到多数同意后发起选举就是现有的 `Timeout`；
  拒绝回复带更高 term 时下台就是现有的 `StepDown`）。躲不开的只有一件：拒绝时用请求里的 commit 位置推进自己
  的 commit——原始 Raft 里 commit 信息只来自 leader 的追加日志消息，spec 找不到动作解释它，视图也帮不上（看成
  正式投票请求会破坏"发送者已升 term 并给自己投票"的不变量）。改法是一个与 pre-vote 无关的一般机制：
  1. 新消息 `CommitInfo { term, commit, commit_term }`（发送者当前 term、它知道的已提交位置和那一条的 term）；
  2. 新动作 `LShareCommit`：任何节点、任何时候可以发出自己的 `CommitInfo`，状态不变；
  3. `LCommitByVote` 换成一般的 `LLearnCommit`：收到 `CommitInfo`，自己日志第 `commit` 条的 term 对得上就可以
     推进 commit；去掉 term 条件（即 B26）；保留"非 leader"（raft-rs 的 leader 不走这条路）；
  4. `StepDown` 认 `CommitInfo` 里的 term；
  5. 删掉 `PreVote` / `GrantPreVote` / `RejectPreVote` 三个动作和两种 pre-vote 消息，正式投票请求 / 回复里的
     `commit` / `commit_term` 字段也删掉（回到原始 Raft 的形状）。
  净变化：删 4 个动作、2 种消息、2 组字段，加 1 个动作、1 种消息。
  代码一侧的视图：pre-vote 请求 ↦ `CommitInfo`（term 取消息 term − 1，raft-rs 总用"自己的 term + 1"发 pre-vote）；
  pre-vote 拒绝回复 ↦ `CommitInfo`（拒绝者的 term）；pre-vote 同意回复 ↦ 不建模（raft-rs 同意时不带 commit，
  B24 由此变成视图约定）；正式投票请求 / 回复、读请求回复 ↦ 原消息 + 一条 `CommitInfo`（一对多，和一条消息带
  多条日志同一个办法）。
  证明一侧：新不变量"网络里每条 `CommitInfo` 都是真的"（由现有约束投票消息 commit 信息的那条推广）；去掉 term
  条件后按 B26 的计划放宽 `ServerCommitPrefix` / `ResponsesAgree` 并补过时 leader 的多数派论证（最费力的部分）；
  删掉 pre-vote 动作对应的证明分支。结果：B24、B26 两条 gate 条件退役。model checking 时要限制
  `LShareCommit` 的次数，它会增加不确定性。
- 和后面两项的关系：B26 在上面的 pre-vote 改法里一并解决，下一项只剩确认与收尾；joint consensus 的新动作从
  一开始就按这个标准写。
- **第二项：读请求（2026-09-25 做完）**。入队、计数、答复拆成三个动作，答复是一条一般规则（`LReadAnswer`：待答读的
  ack 是当前配置的多数派就答到它为止）；raft-rs 的三个捷径都是这条规则紧跟在前一步之后。B35 里"apply 时 leader 有
  待答的读"由此进门（`settle_reads` 验证）。队列 / ack 集合 / 已答 context 集合三样数据判断为必要，保留（理由在
  `../spec/raft-spec.md` A8 段末）。账见 `port-audit.md` §6.11。动作数 +1（26 → 27）：这一项减的是分支不是动作。
- **账（2026-09-25）**：两项做完后 LNextAtomic 27 支（含 A9 的三条成员变更动作；早先各处写的支数漏了它们，
  `raft-spec.md` 里已改）。pre-vote 一项净减 2，读一项净加 1。
- **后续减动作的计划（2026-09-25 定，按值不值分三档）**：
  1. 已排期的两项，净减 2（27 → 25）：`LoseElection` + `LAbdicate` 合成"任何节点随时可以不改 term 退回 follower"
     （放弃竞选或领导权永远安全）——**✅ 2026-09-25 做完**（`LStepAside`，无守卫，27 → 26；证明侧两个 arm 本就同形）；
     `LoadConfig` 并进初始状态——**2026-09-25 决定不做**。原因：ghost log 的回放起点 `init_state()` 不带常量，
     `replay(log)` 从一个固定的空状态开始，初始配置是节点常量 `c.init_config`，回放起点看不见它，配置只能靠第一段
     日志装进来，这正是 `LoadConfig` 存在的理由。要并进 `LInit`，要么让 `init_state` / `replay` 带上 `c`（`replay(` 在
     protocol / port / 原 implementation 里共 286 处，`seg_state` 51 处），要么重写组合定理的 base case（把"每个节点
     日志第一段是 LoadConfig"写成 schedule 前提，初始分布式状态取这一段之后）。两条路都是动基础设施换账面 −1；
     而 `LoadConfig` 本身不是迎合 raft-rs 的东西（任何实现都要装入初始配置，raft.tla 只是把配置当常量），也不碍
     model checking（无守卫、只在最开始跑一次）。
  2. 读探针搭心跳，净减 2 个动作、2 种消息：`ReadProbe` / `ReadAck` 改成
     AppendEntries / AppendResponse 上的可选 ctx 字段，`LSendReadProbe` / `LReadAck` 随之消失。这是 raft-rs 在 wire 上
     本来的形状（心跳的 context 字段），port 的视图已经按"一条心跳两个分量"在做。代价中等偏上：读的安全证明里对
     回声包的推理（`ReadAcksOk`、`ReadsBlocked`）要挪到带 ctx 的 AppendResponse 上，估一到两周。这是唯一让 spec
     真变小的一档。——**✅ 2026-09-25 做完**：26 → 24 分支，消息 8 种 → 6 种（原来写的 25 → 23 是按 LoadConfig 也并掉
     算的；"9 → 7"数错了，本来就是 8 种）。port 版代码只改 ghost 部分；证明侧有一处变松：心跳可以升 follower 的任期，
     回声的任期只知道不低于 follower 原来的任期，`ack_ok` 对任期单调，论证照旧。账见 `port-audit.md` §6.12。
  3. 把"同一条消息的几种结果"合成一个动作，净减 5（24 → 19）：`LGrantVote` + `LRejectVote`；`LHandleAppendResponse` +
     `LHandleAppendReject`；`LFollowerAppendEntries` + `LFollowerHeartbeat` + `LRejectAppendEntries` +
     `LFollowerStaleAppend`。raft.tla 就是这么写的（一条 HandleAppendEntriesRequest 里几种结果）；当初拆开是为了
     ghost log 一段闭一个动作、参数好绑定。这一档是账面上的：内部还是那几个 case，model checking 的状态空间不变，
     好处是和 raft.tla 对得上。留到 B26 那条有结论之后再做：合并 AppendEntries 的处理时正好一起看 stale-append
     那支（B26 的根子）要不要保留。
  - 再往下：`LClientRequest` + `LProposeConfChange` 合成"leader 追加一条 entry"（−1），等 A9-2 之后（追加 conf entry
    的守卫还会变）。不动的：`LShareCommit` / `LLearnCommit`、读的三条（刚拆的）、`LTimeout` / `LBecomeLeader` /
    `LReceiveVoteGranted`（raft.tla 也是三条）、`LAdvanceCommitIndex`。
  - 走完是 27 → 19，再加上面"再往下"那一项是 18（LoadConfig 不做，比原计划多 1 条）；raft.tla 约 10 条，剩下的差距是
    raft.tla 没有的东西：ReadIndex、成员变更、`ShareCommit` / `LearnCommit`、`LoadConfig`。
- 估计：一到两周，不确定性在第 3 步。
- **进展（2026-09-24）**：第 1、2、4、5 步做完，第 3 步做了一半（`LCommitByVote` 换成 `LLearnCommit`，term 条件
  **保留**）。落地和设计有两处出入：(a) 读请求回复 `ReadIndexResp` 不拆成"原消息 + `CommitInfo`"，仍直接触发
  `LLearnCommit`——leader 在一段 `LReadRecvAck` 里连发多条回复，而 `wire_ok` 在动作中途也要成立，第二个分量没地方记；
  (b) B24 没退役：同意回复不建模（零分量消息）正是以"它不带 commit 位置"为前提，所以这条从"边界条件"变成
  "视图约定的前提"，仍在 `step_pre` 里。B26 收窄一格（pre-vote 请求读作 `CommitInfo{term − 1}`，只挡任期高 2 以上的）。
  证明侧 `VoteCommitInfoOk` → `CommitInfoOk`，pre-vote 分支删掉，三处 rlimit 悬崖（都是没改的引理，`StepKind` 变形
  引起）用拆分或加大限额处理。账见 `port-audit.md` §6.10、`coupling.md` §2.1 / §3 / §4 / §5、`../spec/raft-spec.md` §1 末。
- **去掉 term 条件为什么没一起做**：着手前把证明重新推了一遍，比原先估计的深。follower 从更高任期学到 commit 后，对过时
  leader 的 H4 捷径应答是假的（对方日志里不是这条），`ResponsesAgree` 之外 `VotesAgree` / `AllVotesAgree` 也要放宽（这个
  节点之后投出的票带着这段日志）。反驳"过时 leader 凑不齐多数派"靠的是时间先后：假应答一定发生在提交它的那个任期
  选出 leader **之后**，所以假应答者不在那次选举的多数派里；但现有的 commit-transfer 归纳按任期大小递归
  （`lemma_commit_transfer` 的 `decreases u`），中间任期可以比它晚选出来（delayed election），归纳假设对它不成立，
  要改成按选举先后归纳，得给 ds 加"选举顺序"这样的 ghost 历史。另外 A9 的 `TermConfigOk` 依赖"候选人应用的配置由
  比它早的任期提交"，这也是靠 `ServerCommitPrefix` 的任期界。三处一起改，估计两到三周，风险在 Verus 资源。**2026-09-25 定：延后，不排期**；B26 作为
  gate 条件保留（已收窄到"pre-vote 请求的任期比本节点高 2 以上"），spec 精简其余几项照常做。

**去掉 gate 条件 B26（2026-09-24 定；2026-09-25 改为延后、不排期——原因见上面 pre-vote 一项的"去掉 term 条件为什么没一起做"；这里保留原分析和收尾清单）。**

- 问题：spec 的"靠投票推进 commit"（`LCommitByVote`）要求消息的 term 不高于自己。这一条最初只为正式
  投票写（处理前 term 已经升上去，条件天然成立）；加入 pre-vote 后（A7）它第一次真正起作用，而 raft-rs
  拒绝 pre-vote 时会用更高 term 的 commit 位置推进自己的 commit。现在的处理是在入口丢掉这类 pre-vote
  （B26，`valid_incoming`），让 port 版代码拒绝了原版会正常处理的消息，而且丢得比需要的宽（会同意的
  pre-vote 也丢）。
- 判断：推进 commit 本身是对的（位置和 term 都核对过）。冲突在于 follower 的"旧日志捷径"（leader 发来的
  位置低于自己的 commit 时，不看日志直接回复复制到 commit）默认"我的已提交日志，给我发消息的 leader
  都有"。pre-vote 让这个默认对过时的 leader 不成立，它会收到一条假的复制回复。手工分析：过时 leader
  凑不齐多数派（新旧多数派有交集），不影响安全；它对该 follower 的复制会停到它下台为止，不影响集群。
  结论是 spec 比需要的严，不是 raft-rs 的缺陷。
- 做法：
  1. spec 去掉 `LCommitByVote` 的 `vote_term <= current_term`。
  2. 先做小规模模型检查（3–5 节点、几个 term），确认去掉后找不到安全反例；找到的话，停下来，第 4 条
     finding 升级为真问题并写 witness test。
  3. 改安全证明：辅助性质 `ResponsesAgree`（复制回复与 leader 日志一致）换成更弱的一条——回复要么与
     leader 日志一致，要么只发给了 term 低于那段日志提交 term 的过时 leader；`ServerCommitPrefix` 里
     "提交这段日志的 term 不超过自己的 term"一并放宽；再证过时 leader 算上假回复也凑不齐冲突提交的
     多数派（新旧多数派交集论证）。
  4. port 版代码：删掉 `maybe_commit_by_vote` 的对应 requires 和 `valid_incoming` 里的检查，B26 退役，
     pre-vote 路径与原版完全一致。
  5. findings.md：第 4 条移到"验证器标出、但不是缺陷"一表，写明原因是 spec 过严，证明补上后已消除。
- 估计：两三天，风险在 Verus 资源上限（与 A9 安全证明同一片代码）。

**A9-2 之前：纳入 `skip_bcast_commit` 和两个流控接口（2026-09-24 定）——✅ 2026-09-24 完成，账见 `port-audit.md` §6.9。**

三项都是性能 / 资源管理功能，不改变协议状态，预期都不用改 spec。

- `skip_bcast_commit`（commit 推进后不专门广播，等下一次发日志或心跳顺带）：spec 的发送是"允许"不是
  "必须"，少发一轮不需要新动作。要做的是去掉 gate 的 `!skip_bcast_commit`、配置门放行，并检查有没有
  证明用到了"commit 推进后一定广播"；有的话只改证明。
- `adjust_max_inflight_msgs`（单独调整某个 follower 的在途消息上限，0 表示暂停）和
  `maybe_free_inflight_buffers`（释放在途消息缓冲区的内存）：现在是 `[A2 R1]` external_body，只是一层
  包装，底层的 `Inflights::set_cap` / `maybe_free_buffer` 已经验证过。做法：`iter_mut` 改成取 key 再
  `get_mut`（T3，和其他地方一样）；证明只改了缓冲区、复制进度不变，所以 ghost 状态和不变量保持；
  `adjust_max_inflight_msgs` 加前置条件 `cap <= usize::MAX / 2`（底层 `set_cap` 本来就要求）。
- 完成后更新：`coupling.md` §7.3 / §7.5 / §7.6，`port-audit.md` §3.3 配置门表，差分测试加一组打开
  `skip_bcast_commit` 的配置。
- 估计：半天以内。

### A10：快照 / 压缩 + request_snapshot（2–3 周）

原计划（2026-09-07）：spec 加 truncation 动作与 InstallSnapshot；α 已按偏移形状预留（`base_index + entries`，
不压缩时 base ≡ 0 退化，老账不动）；PortStorage 要能压缩；安全证明加"快照 = 已提交前缀"。依赖 A9：快照携带
ConfState，`restore` 要应用配置。

**改为最小 spec 改动的做法（2026-09-24 定，按"spec 保持抽象"的原则）。** spec 里的日志仍是完整的一整条，
不引入"快照 + 剩余部分"的表示。

- 不改 spec 就能消化的：
  - host 压缩日志：port 版代码加 ghost 字段存被丢掉的条目，视图 = ghost 前缀 + 剩下的条目，spec 里什么都没发生；
  - follower 请求快照、leader 收到快照发送结果：只影响复制进度，`next_index` 本来就是 ghost 影子；
  - 快照没准备好（`SnapshotTemporarilyUnavailable`）：先不发，什么都没发生；
  - follower 收到快照、自己第 n 条的 term 对得上（raft-rs `restore` 只推进 commit 的那一支）：就是
    `LLearnCommit`（见 A9-2 之前的 spec 精简项）。
- 躲不开的只有一件：follower 日志对不上，整条日志换成快照（得到"已提交的前 n 条"，这些条目它从来没有过）。
  spec 的最小改动：
  1. 一种消息 `Snapshot { term, index, snap_term, prefix }`，`prefix` 是前 `index` 条的完整内容（spec 消息是
     抽象的，可以带整段日志）；
  2. 发送动作：leader 把自己已提交的前 `index` 条装进 `Snapshot` 发出去，状态不变；
  3. 接收动作：日志对不上时，日志换成 `prefix`，commit 设为 `index`，成员配置按 `prefix` 里的配置条目重算
     （依赖 A9）；对得上时走 `LLearnCommit`。
  安全证明新增不变量"网络里每条 `Snapshot` 的 `prefix` 都是已提交日志的前缀"，其余论证基本沿用。
- 难点在组合定理一层：真实的快照消息里没有 `prefix`，接收方的视图算不出它（发送方可以，它的 ghost 前缀里有）。
  设想的解法是 prophecy：每个节点的证明带一个 ghost 参数 `cp`（"这次运行最终的已提交日志"），接收方把快照
  消息的视图定义为 `Snapshot { .., prefix: cp 的前 index 条 }`；节点证明对任意 `cp` 成立，组合时把 `cp` 取成
  实际的已提交日志，再证它和发送方 ghost 前缀一致（快照是已提交前缀、已提交日志只增不改）。这是对方法框架的
  扩展（节点证明可带组合时才确定的 ghost 参数），不是 spec 改动；也是 `method/failure-patterns.md` 里 prophecy
  在本项目的第一次实际使用。细节未推敲完，风险在组合定理要改多少——A10 开工的第一件事是先把这一层设计定下来。
- 与原计划比：spec 改动从"日志表示改变、所有读日志的动作和证明都改"缩到"一种消息、两个动作"；model checking
  仍在"完整日志"的抽象上做；α 预留的偏移形状仍然有用（port 版代码的日志视图要处理 ghost 前缀）。
- 同期做：异步读取日志（`LogTemporarilyUnavailable` / `on_entries_fetched`），和压缩一样要改存储契约，
  一起改只动一次契约、只过一遍相关证明（2026-09-24 建议）。

### 明确留在门外（论文写明理由）

- **lease read** 与 **check_quorum 的时钟语义本身**：依赖时间假设，clock-free 的 spec 里不可证。
- **apply-unpersisted**（`max_apply_unpersisted_log_limit`）：只有建模重启才能暴露。
- **Restart（崩溃重启）**：raft.tla 主干有此动作；对 tikv 是真实差距，但持久化时序已随 crash-cut
  语义出界。`../spec/raft-spec.md` §6 记录缺口。

### 三条执行纪律

- A7–A10 共约 10–15 周；做完后 raft-rs 除上面几条外全部在 gate 内。
- **Case study 是并行轨道**：trust-quorum（路线 B，最快出结果）可在 A7 期间起手；smoltcp 的 RFC
  spec 是长杆，越早起越好。见 `../case-studies/slate.md`。
- **每期结束重跑三件套**：pinned + rolling 全量验证（0 auto-trigger 注记）、差分测试（gate 扩后两侧
  配置同步放开）、基准。

## 4. 终局：tikv drop-in

三环结构：tikv 不动 / 薄适配壳（raft-rs 同名 API + protobuf 互转）/ 验证核心。门槛是功能覆盖
（A9 是入场券），不是架构。中间里程碑：对 `raft` crate 其他消费者的 drop-in 存在性证明（A6 的宿主
即雏形）。验收：tikv 集群以验证核心跑通功能测试 + tikv 级压测与原版同档。

## 5. 非目标与推迟项

- 自动化（生成器 / 宏 / 完整性 lint 工具化）：follow-up；本阶段全手工，但插桩形状即未来生成器的输出模板。
- 多语言（Go / C++）：follow-up；见 `../method/design.md` §8。
- crash / 持久化时序、多线程、liveness：明确出界。
- ③b 运行时校验器：不做（2026-09-06）；作为方法论层面的降档通道保留在 `../method/design.md`。
- upstream tla-rs 的成员变更 spec：首投不合并；A9 时作为输入，最终可能按 raft-rs 的 joint consensus
  重写。留门：α 的 `value_view` 保持不解释。

## 6. 风险

| 风险 | 现状 | 对策 |
|---|---|---|
| SMT 规模（真实 handler 体量） | `step` 已 rlimit(120)，`become_leader` rlimit(60) | 按 handler 拆引理；rolling Verus 每期复验，cliff 靠拆分不靠调 rlimit |
| A9 的地基改动波及 A4 | 已知非增量点：`rank`、`c_bound`、`servers` | 先做独立项（A7、A8），A9 单独成期 |
| 门外扩展证不出来时的归因 | prove-or-find 的设计意图 | 证不出即候选：先判是机制 bug 还是 spec 抽象太紧，再写见证 |
| 竞品时钟 | Specula（arXiv 2607.25333）2026-07 | 差异化在无界证明与阴性结果有意义；bug 数量不是我们的卖点 |
