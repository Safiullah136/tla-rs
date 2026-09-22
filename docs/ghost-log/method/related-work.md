# Related Work：ghost-log 精化方法的先行工作地图

> 调研文档，2026-08-26
> 结论先行：内核的每个**组件**都有顶会级先例（state=replay(log) ← CCAL；trace 作为
> 模型-代码界面 ← Igloo；归约到原子步 ← IronFleet/CIVL；ghost 事件史 ← FCSL），
> **组合**无人做过：在"独立的原子 TLA 式 spec"与"任意形状的既有实现"之间以 log 为桥——
> 状态+I/O 全耦合、Close/段对齐理论、可复用的对实现全盲串行化定理、同一工件可降档为
> 运行时校验、加行不改行插桩，五样同堂。
> 写论文时须逐篇复核原文表述；本文按记忆整理，个别技术细节需对原文校准。

---

## 0. 对照总表

| 工作 | 场地 | 与内核重合的组件 | 关键缺口（相对本方法） |
|---|---|---|---|
| Igloo (OOPSLA'20) | 分布式协议 → C/Java | trace 作为 spec↔代码界面 | 事件仅 I/O；对齐逐系统手证；无运行时档；双工具接缝 |
| CCAL / CertiKOS (PLDI'18) | 并发 OS 内核 | **state = replay(ghost log)** | log 即 spec（非独立原子 spec 之桥）；无段对齐/串行化定理；代码按层新写 |
| IronFleet (SOSP'15) | 分布式系统（本仓库血缘） | 事件迹 + Lipton 归约 | 归约是纸面元论证（TCB）；impl 每 handler 原子（无跨调用欠账/冲突交错） |
| CIVL (CAV'15+) / Armada (PLDI'20) | 并发程序 | 机器化 mover 归约、策略复用 | 无 trace 工件；代码须入其语言；纯证明 |
| FCSL 历史 (ESOP'15) / Linked-in-Time (ECOOP'17) | 并发数据结构 | ghost 事件史 / **幽灵侧重排事件** | 单对象线性化；无协议 spec、replay 桥、运行时档 |
| IronSync/VerusSync (OSDI'23) | 共享内存并发（Verus 生态） | 精化到原子状态机 | token 化 ghost，无 trace 工件；spec 须按 token 重写；面向线程并发 |
| TaDA/Iris 逻辑原子性、prophecy (POPL'14/'20) | 程序逻辑 | 提交点=Close、晚决策 | 理论构件，非系统方法 |
| MongoDB XM (VLDB'20) / etcd TLA+ 校验 / ShardStore (SOSP'21) / Elle (VLDB'20) | 工业实践 | trace 对 spec 校验 / 从历史搜串行化 | **非形式证明**；对齐问题未形式化；无升档通道 |

---

## 1. 必须正面交锋的两面墙

### 1.1 Igloo（Sprenger 等，OOPSLA'20）——架构同构

链条：抽象协议 —Isabelle 精化→ 以**事件迹**为行为的组件接口模型 → I/O 规约
（Penninckx–Jacobs 风格，POPL'15）→ VeriFast 等对 C/Java 代码放电。"以事件序列为界面
连接模型验证与代码验证"与本方法同构，是已发表工作里最接近的**架构**。

实质差异五条：
1. **事件只有 I/O**（收发/系统调用），无内部状态写入——没有 replay、没有状态耦合；
   guard/效果依赖内部状态的动作不经它的界面表达。
2. **原子性错位由 spec 侧吸收**：接口模型直接设计成事件粒度，"细粒度模型精化原子协议"
   在 Isabelle 里**逐系统手工证明**；无可复用的串行化定理、无 mover 机器。本方法把对齐
   做成理论（Close/投影/开放段）+ 证一次的对实现全盲定理。
3. **无运行时形态**：纯证明链；本方法同一工件可降档为 ③b 校验。
4. **双工具接缝**：Isabelle↔VeriFast 的可靠性联结是其贡献也是信任缝；本方法单验证器闭环。
5. 代码按 io-spec 重注解；无加行不改行纪律。

### 1.2 CCAL / CertiKOS（Gu、Shao 等，PLDI'18）——replay 同构

认证并发抽象层：共享对象的状态**字面定义为全局 ghost 事件 log 的 replay**；每个原语的
spec 是向 log append 事件；环境（其他 CPU）的事件由 oracle 插入。
"state = replay(ghost log)"这一本方法最标志性的构件有此先例，必须点名。

实质差异：CCAL 的 **log 就是 spec**——分层接口按 log 书写、代码按接口**新写**；不存在
"独立的原子 TLA 式 spec"与"任意形状既有实现"之间需要跨越的鸿沟，因此也没有段对齐、
mover 串行化、跨调用欠账这些问题及其理论；无运行时档；场地是单机共享内存内核而非
消息传递协议。一句话：CCAL 用 log **定义**对象；本方法用 log **审判**实现。

---

## 2. 血缘与归约传统

**IronFleet（SOSP'15，本仓库即其 Verus 移植血脉）**：impl 每个 handler 原子对应一个协议
动作（收-算-发一次调用内完成，`fully_closed` by construction——正是本方法标本刻意模仿又
刻意打破的纪律）。其 Lipton 归约处理的是**跨主机实时迹上单 handler 的多次 I/O 事件穿插**，
靠"收全部在发前"的句法纪律，且归约论证在论文附录、**不在验证器内**（TCB 的一部分）。
定位一句话：本方法把 IronFleet 纸面上的归约元论证搬进验证器，并把适用范围从"纪律化的
I/O 粒度"推广到"任意调用内分解，含跨调用欠账与不可交换交错"。

**CIVL（CAV'15 起）/ Armada（PLDI'20）**：机器化的分层原子化精化（yield 点、mover 分析、
归约策略证一次复用）——本方法 mover 引擎（`deposit_settle`）的方法论前辈。缺 trace 工件
与运行时档；代码须活在其语言（Boogie/Armada 方言）中；纯证明。

**IronSync/VerusSync（OSDI'23，同 Verus 生态,审稿人必问）**：tokenized state machine，
线程并发下证代码精化原子状态机。差异：面向共享内存线程交错；ghost 是 token 不是 trace；
spec 须重写为 token 形式；无运行时形态。与本方法互补而非竞争（§10 的多线程推迟项将来
可能借用它）。

---

## 3. 程序逻辑构件（理论地基,不威胁 novelty,须引用）

- **Abadi–Lamport（1991）**：history/prophecy 变量的必要性与充分性——log 是系统化的
  history 变量,Close 时刻贴标签是 prophecy 的推迟解决（见
  `failure-patterns.md` §2 的三原料表）。
- **Lipton（1975）**：mover/归约的原始出处。
- **Herlihy–Wing（TOPLAS'90）**：线性化;晚决定的线性化点是 prophecy 需求的经典来源。
- **TaDA（ECOOP'14）/ Iris 逻辑原子性、prophecy（POPL'20）**：逻辑原子三元组的提交点
  即本方法的 Close;prophecy 的机器化先例。
- **FCSL"histories and subjectivity"（ESOP'15）**：带时间戳的 ghost 事件史作为辅助状态、
  规约写在历史上——ghost-log 内核的程序逻辑近亲（作用域：单并发对象）。
- **Linked-in-Time（ECOOP'17）**：在幽灵侧**重排**事件以事后确定线性化顺序——
  "swap 只发生在幽灵世界、真实记录不动"与本方法同一精神（作用域：单数据结构）。
- **Perennial/GoJournal/Grove（SOSP'19/21/23）**：并发+崩溃安全的系统验证（Go/Iris）;
  崩溃语义是本方法 panic/crash-cut 推迟项将来的对话对象。

---

## 4. 运行时实践（非形式证明,作为需求证据引用）

- **Specula（arXiv 2607.25333，2026-07）**：LLM agent 生成 spec + trace validation，48 系统 / 7 语言 /
  249 bug。它自己承认 48 个系统全部需要修模型，且 "a model can remain inconsistent with the
  implementation in ways we did not catch"——阴性结果是空洞的（model checking 通过可能只因为模型漏了那个
  action）；进入复现的违反里只有 47.5% 是真 bug。本方法的 guard 是过近似（behaviors(impl) ⊆
  behaviors(model)），所以模型满足不变量 ⟹ 实现确实满足；**优势在阴性侧，不在阳性侧**，bug 数量不是
  卖点。在 raft-rs 上，它的四个发现全是活性 / panic 且全在我们 gate 外；我们 A5 的两个发现也是 panic，
  种类同级、数量少两个，故事的差异在"无界证明 + 隐含假设全部显式化"。

- **MongoDB eXtreme Modelling（VLDB'20）**、**etcd TLA+ trace validation（2023–24）**：
  记录实现事件、TLC 对 TLA+ spec 回放校验——没有定理背书的 ③b。两者自述的最大痛点是
  **事件↔动作对齐**（一次事件对应几步、切在哪）——恰是本方法用 Close/投影/串行化形式化
  的对象。引用姿势：不是竞品,是"工业界已在无定理条件下自发做 ③b"的需求证据。
- **Amazon S3 ShardStore（SOSP'21）**：参考模型一致性检查（轻量形式方法）。
- **Elle（VLDB'20）**：从执行历史搜索串行化或报反例——串行化定理的运行时近亲（事务域）。
- **Verdi（PLDI'15）**：网络语义与系统变换器;分布式验证谱系引用。
- **CompCert**："行为 = 可观测事件迹"的最大规模实践（trace 作为语义界面的立场来源）。

---

## 5. 净 novelty 陈述（论文可直接改写）

先行工作证明了每个组件各自可行：状态可以定义为 ghost log 的 replay（CCAL），事件迹可以
充当模型与代码的界面（Igloo），细粒度执行可以归约为原子步（IronFleet 纸面 / CIVL 机器），
ghost 历史可以承载规约（FCSL）,幽灵侧可以重排（Linked-in-Time）,实践界已在无保证条件下
校验 trace（MongoDB/etcd）。**无人做过的是把它们合成一件工件**：一份加行不改行插桩产生的
ghost log，同时（i）以耦合被验证器强制贴住实现的状态与 I/O，（ii）以 Close/投影/开放段
理论正面形式化事件↔动作对齐，（iii）经一条证过一次、对实现全盲的串行化定理连接到**独立
存在的原子 spec**（含不可交换交错的 mover 引擎），（iv）在验证器之外保持为数据对象，
可降档为运行时校验（③b）并可升档回全证明（③c）。机器验证的证据：
`src/examples/deposit{,_batch,_settle}/`（27+28+37 项）与
`src/{protocol,implementation}/Raft/ghost_log*`（Raft 11/11 动作全覆盖）。
