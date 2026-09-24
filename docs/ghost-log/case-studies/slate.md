# Case study 名单：2 个用户多 + 2 个年轻的（2026-09-09 裁决）

用户裁决 2026-09-09：case study 定为 **4 个 = 2 个用户多的 + 2 个用户少、不成熟的**，后者的明确目标是
**真的找到 bug**。本文是三轮调研（Specula Table 1 的 12 个 Rust 系统、用户多槽位候选、年轻槽位候选
与发现）之后的名单。逐系统证据在 `survey/`（24 个文件，约 4.6K 行），评分标准见其中的
`survey/RUBRIC.md` 与 `survey/RUBRIC2.md`（第 9 轴：bug 概率；第 10 轴：两种结局各能写出什么）。

## 0. 名单

| 槽位 | 系统 | 核心 LOC | 代码形状 | spec 来源 | 用户 | bug 概率 | 预估 |
|---|---|---|---|---|---|---|---|
| 用户多 1 | **tikv/raft-rs**（已完成） | 6K | 同步，0 async/unsafe/atomic | 我们（对齐 raft.tla） | tikv | — | 已完成 |
| 用户多 2 | **smoltcp** `socket/tcp.rs` | **2.9K** | `process(&mut self, ip_repr, repr) -> Option<reply>`，0 async/await/unsafe/atomic/Arc/Vec/HashMap，5 个 unwrap | 我们，锚定 **RFC 9293**（规范性文档） | **158 万次近期下载**、4,592 星、105 个反向依赖、Redox/embassy/esp-wifi | 3/5 | 3–5 月（port 仅 2–3 周） |
| 年轻 1 | **oxidecomputer/omicron** `trust-quorum/protocol` | **3.7K** | `Node::handle(msg)`，**0 async/await/unsafe/atomic/panic!** | **他们自己的**仓内 TLA+（39KB，有界：5 节点 / 3 epoch / 密码学抽象） | Oxide 出货的机架控制平面 | 4/5 | 待估（形状最好，spec 现成） |
| 年轻 2 | **apache/iggy** `core/consensus` | ~6.5K 非测试 | 26 async fn（不用 tokio）、38 个 `panic!`、0 unsafe | **无**（只有确定性模拟器） | ASF 顶级项目、4,835 星，集群功能未发布 | **5/5** | 待估 |

替补：**tendermint-rs light client**（用户多槽位次选，2.4K LOC、成本最低 2.5–4 月、仓内 TLA+ 现成）；
**slatedb**（年轻槽位次选，3.2K LOC、真实用户、可与 Specula 同 commit 对拍）。

## 1. 为什么是这四个

**协议族四选四不重复**：共识（Raft）、传输（TCP）、密钥托管与重构（门限秘密共享 + epoch 配置）、
复制（VSR）。评审最容易问的"你的方法只对 Raft 有效吗"因此有直接答案。

**spec 出处的三种形态各有一例**，这条比协议族更要紧，因为"你把 spec 裁剪成代码的样子"是这类工作
最常见的攻击点：

1. **规范性外部文档**：smoltcp 的 spec 锚定 RFC 9293 §3.10.7，我们写 spec 但不能自由裁剪；
2. **系统作者自己写的形式化模型**：trust-quorum 的 TLA+ 在他们仓库里（PR #8347），我们只是把它的
   有界模型检查变成无界证明——spec 完全不是我们的；
3. **完全没有 spec**：iggy 从零手写 VSR，只有确定性模拟器；这一例回答"没有现成 spec 时方法要多少
   代价"。

raft-rs 属于第 2.5 类（spec 是我们按 raft.tla 对齐写的）。

**bug 概率的排序依据**（RUBRIC2 第 9 轴）：最强信号是"这段协议逻辑是该项目自己发明的，还是某个
被反复检验的参考实现的翻译"。raft-rs 的经验正是如此——etcd 翻译过来的主干零 safety bug，Specula
找到的四个全在 tikv 自己加的代码或 etcd 自己写着 TODO 的地方。按这条：iggy（从零手写 VSR，10 个月）
> trust-quorum（自研协议，2025-04 起）> smoltcp（RFC 有 50 年，但实现是自己的，且状态机从未被模型
检查过）> raft-rs（翻译）。

## 2. 调研中已经拿到的 bug 线索（尚未验证）

这些是调研过程中读代码发现的，可以在正式动工前先追：

- **smoltcp #815**（已在 HEAD 确认）：`socket/tcp.rs` 的 `process` 没有 `(Established, Syn)` 分支，
  落进 `_ => { net_debug!("unexpected packet"); return None; }`；RFC 9293 §3.10.7.4 要求回
  challenge ACK。另有 #851（`accepts` 接受了发给别的 socket 的 RST）。
- **omnipaxos** `util.rs:36` 的 `PromiseMetaData::partial_cmp` 不是合法偏序：两个 `(n_accepted,
  accepted_idx)` 相等的不同节点同时满足 `a < b` 与 `b < a`。（omnipaxos 本身因无用户落选，但这条
  线索本身可写。）
- **omicron trust-quorum**：其 issue 跟踪里已有一条说某核心函数 "is probably wrong"。
- **openraft** `core/raft_core.rs:1662` 直接调 `engine.state.update_committed()`，绕过文档声称
  "拥有全部状态转移"的 Engine——结构性异味，不一定是 bug。

## 3. 被否掉的（附理由，避免重复调研）

- **openraft**：形状是所有 async Raft 里最好的（Engine 3.9K、1 个 async fn），但与 raft-rs 同族、
  Specula 4.47 亿状态零发现、std 模式仍需 7–9 周，结论会与 raft-rs 重复。
- **LDK**：`channel.rs` 非测试 14,253 行，加上 channelmanager/chan_utils/channelmonitor 约 43K，
  7 倍于 raft-rs；且安全性质取决于比特币脚本能花什么，交易布局进不变量、不能 `external_body`；
  9–15 月。
- **xline**：CNCF 已于 2025-09 归档，最后人工提交 2024-12；CURP 快速路径判定在异步客户端里。
  纠正一条记录：Specula 在 xline 上"没找到 bug"不构成证据——那次是 `partial-pipeline`、低置信度、
  只生成 spec，没有 TLC 日志。
- **vsr-rs**：1,045 行形状最干净，但零用户、git 历史只有五天，且作者已有 8,391 行 Lean 4 草稿 PR
  证 `NoPanic ∧ PrefixAgreement ∧ Durability`——与我们要证的完全重合。
- **omnipaxos**：形状比 raft-rs 还好、有具体线索，但 2026 年零提交、最后发布 2023-11、五个反向
  依赖中三个属于同一个业余作者；且待验证的代码自 v0.2.2 起改了 1,501+/1,814−，不是任何人在跑的
  代码。卡在"年轻 ≠ 无人用"。
- Specula 表内其余：async-raft（2021 起死亡）、HotShot（已归档、全 async + RwLock）、
  Aptos Quorum Store（原子 + DashMap）、arc-swap/papaya/kanal/left-right（弱内存，方法射程外）、
  Sui（bug 故事最好但 DAG 证明 8–12 周、共 5–7 月）、Autobahn（17 星、零 issue、密码学是作者的
  FIXME）、AptosBFT（形状与证明蓝本都合适，但唯一的 bug 是崩溃窗口且上游不认）。
- 发现轮的其余：restate replicated_loglet（120 await / 15 原子）、commonware simplex（1,204 await）、
  turso mvcc（137 原子）、epkv（16 星无用户）、PGo 生成的 locksvc/dqueue/raftkvs、
  foca/chitchat/corrosion（无清晰 safety 性质）、openmls（33K 行且已有大量形式化工作）。
- **neon safekeeper**（23K 星、2,205 行、仓内 TLA+）与 **malachite**（Quint 模型，但 agreement
  不变量尚未机器检查）未做深度调研，作为替补。

## 3.0 补充方向：不成熟的 Rust Raft 实现（2026-09-24，目的是找 bug）

不占上面四个名额。目的是**证明 refinement 能在真实代码里找到 bug**：raft-rs 主干照 etcd 翻译，协议层很难
再找到 refinement 能抓的 bug，所以专找协议逻辑由作者自己写、还不成熟的 Rust Raft 实现；spec 和安全证明
现成，只需移植、插桩、对接，顺带检验我们的 spec 是否足够抽象。候选：**sile/noraft**（首选，同步、不做 I/O、
约 6K 行）、**erikgrinaker/toydb**（次选）、**deventlab/d-engine**（后备，async 但有作者自己的 TLA+）。
排在 raft-rs 的"spec 精简"之后。详见 `survey/rust-raft-impls.md`。

## 3.1 每个候选走哪条路线（详见 `spec-sourcing.md`）

refinement + 组合定理只需要 spec，不需要该 spec 的安全证明（A4 的 `theorem_compose` 结论就是
`IsValidRaftBehavior`）。所以每个候选有两条路线：**A** 我们写 spec 并证归纳安全性（raft-rs 走的），
**B** 翻译系统作者自己写的、已被模型检查过的模型当 refinement 目标，安全性引用他们的检查结果。
路线 B 的结论要拆成三句（refinement 无界机器验证 / 组合无界机器验证 / 协议不变量在他们的边界内成立），
代价是规模边界不闭合、翻译进信任基、**继承他们的抽象盲区**。

| 候选 | 路线 | 走路线 A 时的证明量级 |
|---|---|---|
| tikv/raft-rs | A（已完成） | 实测：spec 1,692 行 + 分布式安全证明 9,867 行 |
| smoltcp | A，只做状态机符合性 | ≈ 0 额外证明（refinement 本身就是结论）；字节流端到端性质需时间模型，列为未来工作 |
| omicron trust-quorum | **B** | 若走 A 估计 4–6K 行（无日志，但跨 epoch 重构是全部内容） |
| apache/iggy | A | 估计 6–8K 行（VSR 与 Raft 的多数派交集论证同形，结构可平移） |

## 4. 两个可写的结论形态

按 RUBRIC2 第 10 轴，每个候选都要求先写出"全闭合"和"关不上"两种结局的句子。四个都通过：

- smoltcp：全闭合 = **第一个被机器检查的生产 TCP 实现安全性证明**（Bishop 等人的 HOL4 工作明确
  把实现级证明列为非目标，并指向"语义更简单的语言的全新实现"）；关不上 = 三条具体的 RFC 符合性
  发现，其中 #815 已确认在 HEAD 存活。
- trust-quorum：全闭合 = 把作者自己的有界 TLA+（5 节点 / 3 epoch）提升为无界证明；关不上 = 在他们
  的模型边界之外找到问题。
- iggy：全闭合 = 一个没有任何 spec 的从零实现被证安全；关不上 = 在未发布的集群功能里找到 bug。
- raft-rs（已完成）：全闭合已达成；bug 由扩大 gate 到 tikv 自有逻辑那条线负责（roadmap A7–A9）。

**tendermint-rs 即使不做也要引用**：它的两个安全公告（GHSA-6jrf-4jv4-r9mw 高危，验证者地址未检查
是否由公钥导出，投票可伪造；CVE-2022-23507，缺 chain-ID 检查）都落在其 TLA+ 模型的抽象之外——那个
模型注释里写明忽略哈希，把 commit 建模成一组节点名、无签名无 chain ID。也就是说十年的 Apalache
运行在原理上都不可能发现它们。这是"spec 层模型检查不等于实现被认证"最锋利的一个例子，值得写进
motivation，无论是否把它做成 case study。
