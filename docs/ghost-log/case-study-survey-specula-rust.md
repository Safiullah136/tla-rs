# Case study 候选调研：Specula Table 1 的 12 个 Rust 系统

日期：2026-09-09。问题：Specula（arXiv 2607.25333，Table 1）评测的 12 个 Rust 系统里，哪些能做我们
ghost-log refinement 方法的 case study。逐系统的证据（clone、cloc、grep 计数、Specula 记录的逐 bug
分类、公开 spec/证明的检索）在 `case-study-survey/` 目录下，每个系统一个文件；本文是汇总与裁决。

方法的硬约束（决定"能不能"）：核心协议逻辑是顺序 handler（无 async、无 tokio channel 混在逻辑里）；
无 unsafe、无带内存序的原子操作；密码学/序列化可在干净边界后作为 `external_body`；需要（或要写）
原子 spec + Verus 归纳 safety 证明；只证 safety（+ panic-freedom），不证活性、不建模崩溃恢复。
参照点：raft-rs——同步状态机、6K LOC 核心、spec+证明现成，port+插桩+组合约 1 周。

## 1. 总表

| 系统 | 协议族 | 核心代码形状 | spec / 证明 | Specula bug（safety / panic / 活性 / 崩溃 / 弱内存） | 我们能抓 | 预估工期 | 裁决 |
|---|---|---|---|---|---|---|---|
| tikv/raft-rs | Raft | 同步，6K，0 async/unsafe/atomic | 现成 | 4：0/1/3/0/0 | 1（panic） | 已完成 | 基线 |
| openraft | Raft（vote 偏序、lease、prevote、N-way joint） | Engine 3.9K + 依赖 5.5K，1 async fn，0 unsafe/atomic/HashMap；~250 行决策留在 raft_core | 需 fork spec（std 模式 1–2 周 + 证明复查 1 周；adv 模式 +6–9 周） | 0 by TLC（4.47 亿状态），1 个 debug_assert 级审计发现 | — | 7–9 周（std） | 可选：形状最好，但仍是 Raft、无 bug 故事 |
| async-raft | Raft | 2.5K 核心，42 async fn / 115 await，storage 内联 await | 复用我们的 | 8：4/0/3/1/0（TLC 5 + 审查 3） | 4（commit 前置检查、matchIndex 乐观初值可直接关不上；读、快照需扩 spec） | 5–7 周 | 否（2021 起死亡；port = 重写） |
| AptosBFT / Jolteon | 2-chain HotStuff | SafetyRules 等 ~3.5K 同步、0 async/lock/atomic；RoundManager 2.1K 全 async + `Arc<Mutex<SafetyRules>>` | 无 TLA+；LiDO（PLDI'24 Coq）证过 Jolteon safety+liveness，可作蓝本 | 1：0/0/0/1/0（签名先于持久化的双投；上游 #18298 已关、维护者不认） | 0（需加崩溃模型） | 3.5–5 月 | 推荐（有条件）：形状最合适、证明有蓝本，但无 bug 故事 |
| Sui / Mysticeti-C | DAG BFT | Core 同步命令驱动，6.5K 生产 LOC，0 async/unsafe/atomic；但 `Arc<RwLock<DagState>>` 跨任务、64 处 BTreeMap、~160 abort 点 | 无 TLA+；S&P'26 Rocq（LiDO-DAG）协议级证明，不可移植 | 2：0/2/0/0/0（均 TLC 找到，均未修） | 2（panic-freedom 直接命中） | 5–7 月 | 可选：bug 故事最干净、代价最高（8–12 周 DAG 证明） |
| Autobahn | 槽流水线 BFT + DAG 传播 | 2.7K 核心，0 unsafe/lock，但 26 async fn / 88 await，147 unwrap，HashMap 迭代序决定提交序 | 无任何 spec/证明可移植 | 21：12/5/3/1/0（TLC 3 + 审查 18；15 个作者邮件确认） | 11 确定 + 7 有条件 | 4.5–6 月 | 可选：与 Specula 重叠最大，但 17 星无人维护、密码学是 FIXME |
| spdm-rs | 设备认证/AKE 会话协议（DMTF SPDM） | 20K 核心，`no_std` + `forbid(unsafe)`，0 atomic/HashMap，`maybe_async` 在 `is_sync` 下完全同步（已验证可编译）；21 个 `handle_*` 响应端 + 7 态连接机 + 3 态会话机；post-send 状态迁移需搬进 step | 无；Tamarin 模型（USENIX Sec'23/CCS'25）只给性质清单 | 10：6/1/2/0/0（+1 策略；8 个开发者确认；3 个已修、3 个仍在 HEAD） | 5–6 | 3–4.5 月 | 可选（强二线）：协议族不同、bug 60% safety 型、Intel 维护 |
| HotShot | HotStuff-2 | 10.5K，96 async fn，全部状态在 `Arc<RwLock<Consensus>>`，3 处 unsafe ManuallyDrop | 无 HotStuff-2 机器证明 | 6：1/0/1/2/0（+2 有条件） | 1 | 8–11 月 | 否（已归档，port = 重实现） |
| Aptos Quorum Store | Narwhal 式传播（无一致性性质） | DashMap + AtomicU64 混合序、每消息 spawn、6 个 select! | — | 2：0/1/1/0/0（均审查/测试） | 0 | — | 否 |
| arc-swap | 无锁指针 | 37 unsafe、53 Atomic、27+~115 Ordering | — | 8：0/1/0/0/7 | 0 | — | 否（弱内存） |
| papaya | 无锁 HashMap | 109 unsafe、39 Atomic、77 Ordering | — | 6：2 不变量/1 死锁/2 活锁/1 泄漏 | 0 | — | 否 |
| kanal | channel | 113 unsafe、17 Atomic、50 Ordering + 11 fence | — | 3：2 不变量/1 UAF | 0 | — | 否 |
| left-right | 双副本读写分离 | 11 unsafe、28 Atomic、26 Ordering | — | 3：2 UAF/1 panic | 0 | — | 否（`Aliased<T>` 双所有权 Verus 表达不了） |

（bug 分类见各系统文件 §5；"我们能抓"= 给定合适 spec 后会以关不上的动作或证不出的 panic-free 义务出现。）

## 2. 结论

**能做的只有 4 个，都不是 quick win；4 个并发库和 HotShot、Quorum Store、async-raft 是"否"。**

三条硬结论：

1. **并发库整族出局**（arc-swap / papaya / kanal / left-right）：bug 本质是内存序与 UAF，Verus 没有弱内存
   模型；它们各自的对照工具是 loom/GenMC 式无状态模型检查或 VerusSync，不是我们。检索未发现任何
   Rust 验证器（Verus/Prusti/Creusot/Kani）验证过这四个 crate。
2. **代价由 spec+证明决定，不由代码决定**。四个可做的里代码 port 都是 4–8 周量级，差别在证明：
   openraft 能 fork 我们的 Raft 证明（周级），Jolteon 有 LiDO 的 Coq 蓝本（4–6 周），SPDM 的不变量偏
   局部（3–5 周），Mysticeti/Autobahn 从零写拜占庭归纳不变量（8–12 周，Moonshot 的 Ivy 证明 190 条
   不变量 / 140 人时是最近的数据点）。
3. **"找到 Specula 的 bug"只在三个系统上成立**：Sui（2/2，都是 panic，未修）、spdm-rs（5–6/10，
   safety 型，其中 3 个仍在 HEAD）、Autobahn（11–18/21，但代码无人维护且密码学是作者自己的 FIXME）。
   openraft 和 AptosBFT 上 Specula 本身没找到 safety bug，我们只能给"0 safety bug + N 个 panic 义务"
   的正面结果。

## 3. 推荐

三个 case study 的定位是：raft-rs（已完成，最复杂、有 tikv 落地）+ 两个"有名气、不必这么复杂、
最好不同协议族"的仓库。按这个标准：

- **第二个：spdm-rs（推荐）。** 唯一一个同时满足"不同协议族 + 直接对拍 Specula + bug 以 safety 型为主 +
  代码形状合格"的系统。`no_std`、`forbid(unsafe)`、零原子、`is_sync` 下纯同步、`fn` 指针密码学边界，
  是真实安全库里少见的可移植形状；DMTF SPDM 是 PCIe/CXL IDE、TDISP 的底层标准，CVE-2023-31127 证明这
  个协议的状态机 bug 是真实且严重的。预算 3–4.5 个月，主要风险是从散文标准写两角色 spec 并证到
  transcript/key 一致性——需要把 Tamarin 论文的性质清单当作 spec 的外部锚点，避免 spec 变成对
  spdm-rs 自己读法的复述。
- **第三个：二选一。** 若要 BFT 族，选 **AptosBFT**（SafetyRules 层是为审计而隔离的同步模块，LiDO 给
  出 Jolteon 的不变量结构，Aptos 主网、6.4K 星；代价 3.5–5 月；弱点是没有 bug 故事，除非加崩溃模型去
  裁决 #18298）。若要"同 spec 不同代码形态"的低风险第三个，选 **openraft**（Engine/Runtime 架构就是
  方法的教科书形状，Specula 的 `INSTRUMENTATION.md` 已把 15 个 handler 映射到动作；7–9 周；弱点是
  仍是 Raft，且 0.10 是每天变的 alpha）。
- **不推荐 Sui 和 Autobahn 作为主线**：Sui 的 bug 故事最漂亮，但 DAG 证明 + `RwLock<DagState>` 重构是
  5–7 个月；Autobahn 是 Specula 的旗舰，但它是 17 星、零 issue、自述关掉密码学的原型，"证明了它"的
  外部价值低。

同时对比时要写清一句：Specula 的 raft-rs/openraft 结果（TLC 数亿状态 0 safety 违例）是我们
"门内零 safety bug"结论的外部佐证；而 Specula 在这 12 个系统里的 65 个 bug，落在我们射程内的约
35–40 个全部以"有 spec 的前提"为条件——spec 从哪来、代码能不能进 Verus，是两个方法之间真正的差距。

## 3.1 选题口径修订（2026-09-09 裁决）

用户裁决：case study 从 3 个改为 **4 个 = 2 个用户多的 + 2 个用户少、不成熟的**，后者的明确目标
是**真的找到 bug**。依据是本调研的反相关数据（§1 表 + 上面 Sui/Aptos vs Autobahn/spdm-rs 的对比）：
在成熟系统的核心里找 safety bug 概率本来就低，把"找 bug"的指标压在一个用户量大的系统上是错配。
分工：

- **用户多（2 个）**：raft-rs（已完成）+ 1 个。价值是"能验真实生产代码"，bug 不是 KPI；
  在这类系统上的 bug 产出主要靠 panic-freedom 与"该项目自有逻辑"两条杠杆（roadmap §5 0b/0b-0）。
- **用户少、不成熟（2 个）**：价值就是 bug。选择标准变为"小（可在数周内验完）× 协议状态机 ×
  有 safety 性质 × 代码形状合格 × 尚未被形式化方法扫过（或被 Specula 扫过、可对拍）"。
  本表里天然属于这一类的是 Autobahn（17 星、21 bug、12 个 safety 型）与 spdm-rs（58 星、10 bug、
  6 个 safety 型、Intel 维护）；此外还需另行调研 Specula 表外的年轻 Rust 系统。

## 4. 之前停车的候选（tendermint-rs、smoltcp、omnipaxos、LDK）

未在本轮重查。它们与本表的关系：omnipaxos 与 openraft 同类（Rust 共识库，同族）；tendermint-rs
light client 与 spdm-rs 同类（非共识的协议状态机，性质是验证规则一致性）；smoltcp 与两者都不同
（TCP 状态机，spec 可锚定 RFC 9293）。若最终第三个选了 AptosBFT/openraft，这几个可以作为替补按
"是否与 Specula 重叠"降权处理。
