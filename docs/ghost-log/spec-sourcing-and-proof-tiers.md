# spec 从哪来、要证多少：两条路线与四个候选的分级

日期：2026-09-09。适用范围：方法层（不限于 raft-rs）。配套文档：`case-study-slate.md`（名单）、
`case-study-survey/`（逐系统证据）、`spec-raft-tla-alignment.md`（对齐记录的范例）。

## 0. 结论

流水线本来就是可分层的：**refinement + 组合定理只需要 spec，不需要该 spec 的安全证明**。
A4 的 `theorem_compose` 结论是 `IsValidRaftBehavior`（是分布式模型的合法行为），
`theorem_compose_safety` 才多走一步接上 `lemma_invariant_holds_throughout_behavior`。
把最后这一步换成"这个 spec 已被别人的 TLC/Apalache 检查过"，前面一行都不用改。

于是每个 case study 有两条路线可选：

- **路线 A（完整链）**：我们写 spec + 证归纳安全性 + refinement + 组合。raft-rs 走的这条，结论是
  一句话的端到端安全性。
- **路线 B（接现成模型）**：把系统作者自己写的、已被模型检查过的 TLA+（或 Quint / FizzBee）翻译成
  Verus spec 当 refinement 目标，安全性那一步引用他们的模型检查结果。

**路线 B 不是妥协，是卖点**：方法要的是 spec，不是 proof。有一份被检查过的模型就能接上流水线，
门槛大幅降低。论文结构因此是"一个完整闭链的深度样本（raft-rs）+ 若干展示接入代价的样本"，
比四个都做全链更有说服力也更诚实。

## 1. 路线 B 的结论必须拆成三句话

不能连成一句，因为三句的量词范围不同：

1. 代码的每个 handler 段 refine 该 spec 的某个原子动作 —— **无界、覆盖全部执行、机器验证**；
2. N 份节点证书 + 因果调度 ⇒ 该 spec 的分布式模型的合法行为 —— **无界、机器验证**；
3. 该 spec 在 `<他们的边界>` 内不违反不变量 —— **他们的模型检查，有界**。

分工是合理的：我们做模型检查做不了的那一半（真实代码的所有执行），他们做模型检查最擅长的那一半
（小规模下的协议推理）。而且可组合——将来谁把第 3 条用 TLAPS 或 Verus 证了，我们的结论自动升级。

## 2. 路线 B 的三条代价

**(a) 规模边界不闭合。** 部署可能是 8 个节点、几百个 epoch；他们检查的是 5 节点 / 3 epoch
（trust-quorum）或 7 节点 / 7 区块 / 深度 30（tendermint）。缺口留在那里。可辩护的理由是实现层
bug 基本与 N 无关（一个 handler 做错事在任何 N 下都做错），但这是经验论证，不是证明，必须写明。

**(b) 翻译进了信任基。** 手工把 TLA+ 翻成 Verus spec 是未验证的一步；翻错了，我们 refine 的就不是
被检查过的那个模型。缓解办法是现成的纪律：照 `spec-raft-tla-alignment.md` 的做法逐动作写对齐记录，
并把他们的 `.cfg` 拿来对翻译后的模型跑一遍回归。

**(c) 继承他们的抽象盲区——最要命的一条。** 反面教材是 tendermint 轻客户端：它的 TLA+ 把 commit
建模成一组节点名，没有签名、没有 chain ID（模型注释里自陈忽略哈希）。如果直接拿它当 refinement
目标，一段**跳过签名校验的代码照样 refine 得上**，GHSA-6jrf-4jv4-r9mw 与 CVE-2022-23507 我们同样
抓不到。抽象边界是谁画的，盲区就跟着谁走。

**中间路线（推荐）**：拿他们的模型当底稿，把被抽象掉的关键字段补进去，再用他们现成的 `.cfg`
重跑 TLC。模型和配置都在手上，扩一点再查的成本远低于从头证。

## 3. 路线 B 的适用范围

| 候选 | 现成模型 | 边界 | 能否直接翻译 |
|---|---|---|---|
| omicron trust-quorum | 仓内 TLA+（`tla/trust_quorum.tla`，39KB，PR #8347） | TLC，5 节点 / 3 epoch，密码学抽象 | **能**，最适合这条路线 |
| tendermint LC | 仓内 TLA+（`Lightclient_A_1.tla` 444 行 + `Blockchain_A_1.tla` 176 行）+ 11 个 MC 配置 | Apalache BMC，7 节点 / 7 区块 / 深度 ≤ 30 | 能，但盲区问题最严重（见 §2c） |
| slatedb | 仓内 FizzBee 模型 | 有界 | 能（形式不同，思路一样） |
| smoltcp | TLA+ Examples 的 `tcp.tla`（330 行，11 状态） | **没有序号** | **不能**——翻过来表达不了想要的性质，须按 RFC 9293 自写 |
| apache/iggy | 无 | — | 不适用，走路线 A |

实操细节：别人的 TLA+ 通常写在整系统级（变量是"节点 ↦ 状态"的函数加一个消息集合），而我们的架构
分两层——`LNextAtomic` 的单节点原子动作，和带网络的分布式模型（`refinement_proof/state_machine.rs`）。
需要把他们的 spec 拆成这两层。好在协议类 TLA+ 的动作本来就写成"节点 i 做 X"，拆分基本是机械的。

## 4. 走路线 A 时要证多少：三层分级

标定（raft-rs 实测，2026-09-09）：

| 部分 | 行数 |
|---|---|
| 原子 spec（`raft.rs` 700 + `raft_refinement.rs` 515 + `raft_composite.rs` 407 + `types.rs` 70） | **1,692** |
| 方法层，跨系统复用（`ghost_log.rs` 1,775 + `ghost_log_compose.rs` 804） | 2,579 |
| **分布式安全证明**（`refinement_proof/`，其中 `invariants.rs` 一个文件 2,607） | **9,867** |
| 端口耦合层（`coupling.rs` + `compose_bridge.rs`） | 1,805 |

那 9,867 行绝大部分在做一件事：Raft 的一致性是从很多节点各自的局部动作里**涌现**出来的全局性质，
必须构造归纳不变量，还要带 8 个 ghost 历史变量（term_log / term_leader / term_voters / term_commit /
term_commit_quorum / vote_log / pre_election_votes / commit_log）。决定证明代价的正是这一点：
**性质是全局涌现的，还是局部的。**

**第一层：性质是局部的，refinement 本身就是结论，额外证明接近零。**
- **TCP 的状态机符合性**（"代码走的每一步都是 RFC 9293 允许的转移"）——这就是 refinement 的定义。
  AdaCore 用 SPARK 对 CycloneTCP 做的正是这一层（覆盖 25% 的函数，找到 2 个 bug）。
- **tendermint 轻客户端的验证谓词**——性质是一步之内的条件命题（给定信任期内 <1/3 作恶），不跨节点
  涌现。估计 1–2K 行。

**第二层：有现成的不变量结构可抄。**
- **iggy 的 VSR**——view change 保住已提交前缀的论证与 Raft 的 leader completeness 同形（多数派交集），
  我们那 9,867 行的结构能大部分平移。估计 6–8K 行。风险不在证明，在他们是手写变体，标准不变量可能
  不适用——而那正是我们要的（不适用处即 bug 候选）。
- **omicron trust-quorum**——没有日志，`log_induction_*` 那三四千行直接消失；但跨 epoch 的配置重构
  正是 Raft 里最难的那部分，在这里是协议的全部。估计 4–6K 行。密码学公理化后性质变成份额计数。
- **slatedb**——CAS + epoch 围栏，是租约 / fencing 的经典模式（Chubby、Delos 的 sealing）。1–3K 行。

**第三层：真正的研究工作。**
- **TCP 的端到端字节流完整性**（"接收方交付的是发送方发出的前缀"）——要处理 32 位序号回绕，还要
  处理旧连接的重复包污染新连接，而防住后者的机制是 TIME_WAIT 的 2MSL 加初始序号选择，**本质上依赖
  时间假设**。没有时间模型证不出来，加了就是独立一篇。**建议：先做第一层，把第三层显式列为未来工作。**

## 5. 两个通用前提

**没有一个候选有现成的归纳不变量。** trust-quorum 的 TLA+ 有不变量但只被 TLC 有界检查过；tendermint
那两篇论文（arXiv:2010.07031、ISoLA 2020）结尾写着"我们计划构造归纳不变量"然后没有；raft.tla 本身的
不变量也不是归纳的，我们那 9,867 行里相当一部分就是把它加强成归纳的。所以走路线 A 时每个候选都要
重做这一步——**而这一步是人力密集的迭代，也是最容易超期的地方，不是 Verus 的能力问题。**

**Verus/SMT 的实际痛点是多数派计数，不是算术。** 我们在 Raft 里为了让 SMT 接受"这个集合的势 ≥
quorum"，专门做了见证式计数引理（`lemma_replicator_count` 那一套）。trust-quorum 的门限份额计数会
重复踩同一个坑。反过来，序号的 mod 2^32 比较、窗口算术这类 SMT 处理得比集合基数好得多，TCP 在这点上
反而占便宜。

## 6. 四个候选的路线选择（建议）

| 候选 | 路线 | 理由 |
|---|---|---|
| tikv/raft-rs | A（已完成） | spec + 证明都在手上；作为唯一完整闭链的深度样本 |
| smoltcp | A，但只做第一层性质 | 现成 TLA+ 无序号，必须自写；状态机符合性不需要全局归纳证明 |
| omicron trust-quorum | **B**（可选择性加强后重跑他们的 TLC） | 他们的 TLA+ 就在仓里，spec 完全不是我们的——这是"你把 spec 裁剪成代码的样子"这条攻击的最强回应 |
| apache/iggy | A | 没有任何模型；VSR 的不变量结构可抄；同时回答"从零开始要多少代价" |
