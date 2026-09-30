# Round 3 / Round 4 综合复评

日期：2026-09-30。目标：OSDI；本篇只验证单线程协议核心，多线程共享内存验证留待后续。

阅读范围：[round3](../case-studies/survey/round3/README.md)、[round4](../case-studies/survey/round4/README.md) 及其候选报告。结合此前未读取这些报告的[独立调研](README.md)，本次另行克隆 Timely、Restate shared core、Crucible，核对源码、官方协议文档、论文和关键修复。本文是选型判断，不是候选实现已经通过验证的结论。

## 1. 结论与优先级

**最值得优先试做的是 Timely progress tracking；Restate shared core 应明显上调；SCTP 保留为强候选，ureq-proto 保留为风险较低的补充案例。TiKV 和 Crucible 的系统价值很高，但尚未满足本文的代码边界条件。**

这里的“优先”指先投入一个有退出条件的可行性实验，不代表九条已经全部满足，更不代表能在几个月内完成已经得到验证。

| 候选 | 综合判断 | 最有价值的论文证据 | 尚未跨过的主要门槛 |
|---|---|---|---|
| **Timely progress tracking** | 第一优先，主案例潜力最高 | 既有独立协议证明 → 带批处理、抵消和层次化实现的真实 Rust；Materialize 集成 | worker/host 契约、Rc/RefCell、嵌套 scope、当前实现与旧模型的差异 |
| **Restate sdk-shared-core** | 从 Optional 上调为优先候选 | 真实 durable execution SDK；重放、通知顺序、eager/lazy 与取消语义 | 独立抽象模型尚需建立；SDK 一侧定理不能冒充整个系统 exactly-once |
| **sctp-proto** | 保持强候选 | RFC 来源；旧 reset 影响复用的新 stream 的实际 bug；重传/重组/代际映射 | reset、PR-SCTP 必须纳入；完整验证闭包；下游持续采用 |
| **ureq-proto** | 低风险补充／较快 pilot | 外部 RFC；跨 read、跨 chunk 的可见输出；ureq 下游替换 | 必须超越 parser/FSM；兼容模式和真实输出合同 |
| **Crucible** | 高价值、有条件；暂不作为最先启动项 | 复制块存储、flush、修复和故障恢复 | 原子共享状态、Upstairs/Downstairs 闭包、约 10K 的双端范围、无现成形式模型 |
| **TiKV classic 2PC** | 高价值、有条件；下调立即开工优先级 | 大规模系统、作者模型、原子性 bug，能衔接 raft-rs | latches/snapshot/write 的合同、ConcurrencyManager、必须披露被排除的优化 |
| **Trust Quorum** | 保留为作者模型来源的备选 | 工业机密分享与重配置，作者 TLA+ | 单一厂商影响面；Nexus 依赖；模型消息选择限制；评测环境 |
| **MQTT rumqttc** | 小规模 bug 实验／补充，不优先当主案例 | 标准明确；已复现 packet identifier 复用 | 维护状况；客户端核心较小；broker 扩展重新引入共享状态 |
| **Temporal SDK core** | 排在 Restate 后面 | 用户基础强、复杂工作流重放 | 统一抽象合同和实际验证闭包比 Restate 难；不应按整个 Temporal 生态计算该核心覆盖 |
| **IBC / Helios** | 有价值备选 | IBC 有跨链标准；Helios 有独立执行规范 | IBC 上游停滞及类型闭包；Helios 代码与规范接近、方法差异展示较弱 |

如果只增加两个案例：先试 **Timely + SCTP**，兼顾系统深度和独立标准。如果 SCTP 范围过大，用 **ureq-proto** 替代；如果更看重 durable execution 的系统故事，则用 **Restate** 替代，但模型来源多样性需要在论文中说清楚。没有必要把所有候选都做成完整证明。

## 2. 对现有报告的评价与修正

报告最有价值的是具体定位到 handler、状态结构、规范条款和 issue，而不是停在项目名单。对大量 async/shared-state 项目的排除也节省了后续时间。但表格中的 ✓ 比实际证据更强，应作如下修正。

### 2.1 同步函数不等于单线程验证边界闭合

必须追踪 handler 读写的状态和依赖合同。把 shared memory 包在同步方法里，或者给它一个 `external_body`，不能就算满足第一条。

- TiKV 的 ConcurrencyManager、resolved-ts 的共享读进度正是安全性关键路径，不能把“并发交接正确”作为方便的假设后宣称验证了这些机制。
- Crucible `Upstairs::apply` 同步是真的；`UpstairsConfig.generation: AtomicU64` 也是真的。注释说改变 generation 的操作只用于单元测试，但对应分支和 Acquire/Release 操作仍在生产源码中。`DownstairsClient.client_delay_us: Arc<AtomicU64>` 明确由核心写、I/O task 读。需要明确且经过审查的切分或改造，不能直接打 ✓。
- WireGuard 的原子“可能可替换”不等于原实现满足限制；共享 rate limiter 也不是普通局部计数器。
- Holo 有 stats atomic，MQTT broker router 有原子/锁，二者不能仅凭 handler 同步就视为原样合格。

反过来，Timely 的 worker-local `Rc<RefCell<_>>` **不等于跨线程共享内存**，不应仅因此排除。可把每个 worker 作为协议参与者，通信实现放在 host。但实际所需的交付、计数和因果顺序合同必须列出并落实，不能把全系统进度安全直接当作通信层公理。

### 2.2 “有 spec 来源”与“已有可用模型”分开

标准和作者协议文档是合法来源，没有 TLA+ 不自动失格。Restate 因而不能简单以“没有现成形式模型”排除。反过来，有一个 TLA+/SPIN 文件也不代表覆盖所选性质：

- SCTP 的已发表 SPIN 工作主要研究连接建立/关闭等；不能直接当成 reset、PR-SCTP、数据交付完整模型。
- TiKV 的旧事务模型不能替代当前 async commit、1PC、shared locks 等机制的规范。
- IBC 作者模型实际检查的 invariant 较弱，不能把未检查的完整 packet safety 写成已有结果。
- Timely 有一般性协议证明，**并非只有有限规模模型检查**。

此外，model-checkable 是一种能力要求。有限实例 TLC 通过 + 任意规模代码到 spec 的 refinement，仍不自动得到任意规模系统安全；后者还需要参数化 spec 安全证明，或明确使用已有定理及其假设。

### 2.3 Safety 的排除理由应更准确

“功能正确性”“单节点”“不是 consensus”都不是不能表示 safety 的理由。例如“输出错误结果”有有限坏前缀。某些 CRDT 等操作集得到不同状态的性质也可写成不变式。但它们是否契合本文重点、是否有适当顺序核心、是否能展示方法增益，是另一层选型判断。

“未确认消息最终重传”“最终补偿完成”是活性。可以证明重传所需信息未被错误丢弃、旧取消信号未被错误复用等 safety，但不能把二者混称。

### 2.4 规模、影响力、评测与 bug 不能提前算通过

- 旧报告多用去测试后的 `cloc` code LOC，独立报告多用去常规测试后的物理行数；两者不能直接比较。部分脚本按首个列首 `#[cfg(test)]` 截断的做法还需检查是否误删其后的生产代码。
- 要统计数据结构、被调用逻辑、输出生成、恢复路径的验证闭包，同时单列可信代码；不能只报最漂亮的 handler 行数。
- crate 下载不是用户数；母项目采用不是所选版本/功能部署的直接证据。Restate 的低星数也不适合用来否定跨 SDK 的间接影响。
- “可以替换并评测”目前都是计划，**性能不下降没有任何候选在本轮被实测证明**。
- 已有 issue 是线索。还要确认合法输入、受影响版本、故障假设以及 bug 在验证范围内。Crucible 客户损坏报告的根因尚未确定，不能提前计为我们一定覆盖的协议 bug。
- “没有找到既有代码证明”应保留这个措辞。smoltcp 不能再标为没有代码级验证：已有 Kani/TCP 检查及 S&P 2024 poster，虽不等于完整任意规模证明，仍违反用户当前第八条的严格版本。[seL4 Summit 2023](https://sel4.systems/Summit/2023/abstracts2023.html)、[S&P 2024 poster](https://sp2024.ieee-security.org/downloads/SP24-posters/sp24posters-final3.pdf)。

## 3. Timely：最能支撑方法价值，但不能低估已有工作

复核版本：`9efd010790a4368c30be6d803f1e4066187179e2`。

源码 `progress/` 没有直接 unsafe、atomic 或 async；状态包含 worker-local `Rc<RefCell<_>>`。`Subgraph::schedule` 依次接收 frontier、收集输入计数、收进度消息、传播、调度子算子和发送进度。`ChangeBatch` 延迟合并 signed updates，广播前 compact。`propagate_pointstamps` 的注释还明确指出一些内部动作必须在返回前原子完成。这里不是一个简单的“一输入对应一个规范步骤”。[固定版本源码](https://github.com/TimelyDataflow/timely-dataflow/tree/9efd010790a4368c30be6d803f1e4066187179e2/timely/src/progress)。

建议安全目标：**系统对某算子宣告一个时间范围已完成时，不存在仍可能为其产生该范围输入的合法在途消息或 capability。** 这能联系到提前完成计算/释放状态的实际后果；不是证明 frontier 最终推进。

方法展示应选择：多次 update 的合并与正负抵消、延迟广播、局部传播工作表、内外 scope 的时间戳映射。抽象 spec 保留工作/消息/capability 的语义，不复制 SmallVec、clean prefix 或各缓存布局。不能只证明 `ChangeBatch::compact` 的数组代数然后称验证了 distributed progress。

已有 [ITP 2021 论文](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.10) 证明 exchange、local propagation 及组合协议安全；还讨论了原 TLAPS clocks 模型不能表达的一些现代实现行为。论文结尾描述 executable formalization 与 Rust 的比较测试，而非现有 Rust 代码的 refinement 证明。我们的候选贡献是打通这一代码连接，并明确处理当前实现差异，**不能主张首次任意规模进度安全证明**。

层次化数据流应作为独立门槛。既有研究将其列为扩展方向，不能声称 flat 模型天然覆盖 nested scopes；参见 [Decova 学位论文 §9.3](https://www.research-collection.ethz.ch/bitstream/handle/20.500.11850/444762/1/Decova_Sara.pdf)。可以先验证 flat 核心，但若真实评测依赖 nesting，就必须补上组合/投影证明或诚实缩小覆盖范围。

实际影响证据较强：本轮重新读取 Materialize `Cargo.toml`，依赖 `timely = "0.31.0"`，patch 列表未替换 timely。[Materialize manifest](https://github.com/MaterializeInc/materialize/blob/main/Cargo.toml)。这支持真实集成路线，但不代表本次 master commit 就是该发布版，pilot 应固定实际下游版本。

bug 故事需要克制：[PR #327](https://github.com/TimelyDataflow/timely-dataflow/pull/327) 来自已有验证研究，并且维护者追问是否仅修正 validator 要求，而非已观察到算子违规；不能包装为我们的发现或确定生产数据损坏。[#654](https://github.com/TimelyDataflow/timely-dataflow/issues/654) 则有 Materialize/Differential 的实际崩溃栈和复现链接，可作为新实现优化导致回归的候选。

pilot 成功条件：至少贯通一次包含合并/抵消的实际进度传播到对外 frontier；列清数据通道与进度通道合同；处理一个历史回归；验证版跑回实际 worker。若只能证明 flat 数组辅助函数、必须信任核心 frontier 安全，就不能升为主案例。

### 代码覆盖比例估算（后续实测补充）

对上述固定 commit 重新用 `cloc` 统计 Rust code LOC，排除空行、注释、examples/benches/独立 tests，仅计五个库的 `src/`。八个 `#[cfg(test)] mod test/tests` 块被移除，并检查其后无其他生产代码。结果：

| 范围 | code LOC |
|---|---:|
| `timely/src/progress/` | 2,141 |
| capability + generic builder_raw/builder_rc + pull/push counters | 791 |
| 候选完整进度核心 | **2,932** |
| `timely/src/` 全部 | 6,914 |
| `communication/src/` | 2,260 |
| `bytes/src/` + `container/src/` + `logging/src/` | 476 |
| 仓库五个库的生产 Rust 源码合计 | **9,650** |

因此，仅 `progress/` 占主 crate **31.0%**、五个库合计 **22.2%**；加上上述能力/计数接入，候选范围占主 crate **42.4%**、五个库合计 **30.4%**。这些是选定源码范围比例，不是当前已经证明的比例（本候选尚未开展代码证明）。还不包含第三方依赖、Differential Dataflow 或 Materialize。嵌套 scope、泛型实例、输出观察点和可信 helper 的排除会改变最终证明覆盖；不能凭覆盖整个目录就主张完整进度安全。

## 4. Restate：被总表低估，值得先于 Temporal 试做

复核版本：`511152beec29e2c1c7ffd7dfd766e0284322c836`。

对 `src` 重新检索没有发现 unsafe、atomic、Mutex 或 async fn；核心以同步 VM API 接收字节、系统调用和运行时通知。旧报告给出的 VM 约 3.8K、非生成 crate 约 6.4K 是有希望的范围，但还需按验证闭包复计。

官方 [README](https://github.com/restatedev/sdk-shared-core/blob/511152beec29e2c1c7ffd7dfd766e0284322c836/README.md) 列出 TypeScript、Python、Go、Ruby、Rust SDK 使用它。这比独立库星数更有意义；还需固定一个实际 SDK 版本完成集成，不能将五个生态下载量相加当成唯一用户数。

已读 [Service invocation protocol](https://github.com/restatedev/sdk-shared-core/blob/511152beec29e2c1c7ffd7dfd766e0284322c836/docs/service-invocation-protocol.md)。来源足够明确，可以建立抽象模型：持久 journal、当前 attempt、逻辑 command、notification 及其顺序、终止状态。模型不用复制具体 handle map 和 replay buffer。

建议优先性质：

1. 对已持久记录结果的 run，不再次请求执行 closure；未持久记录的副作用不能据此保证 exactly-once。
2. 返回给业务代码的 completion 对应正确逻辑调用，并保持协议规定的通知观察顺序。
3. replay 与历史不相容时，不能继续产生违反约定的新输出。具体哪些 payload 字段要求一致，应从版本化协议/选项确定，不能默认逐字节全等。
4. eager/lazy 状态读取的优化维持同一抽象键值语义。
5. 若纳入 cancellation，旧取消通知不能错误影响之后创建的补偿调用；这不同于保证补偿最终成功。

最好的新核对证据是 [PR #95](https://github.com/restatedev/sdk-shared-core/pull/95)：修复把不存在的 handle 当作完成，以及 cancellation handle 消费后的状态处理；附带 reserve → sleep → cancel → unreserve 的回归测试。它提供具体业务影响，而不只是一个 parser panic。[PR #57](https://github.com/restatedev/sdk-shared-core/pull/57) 则处理 replay 中新增 await 与历史不相容的检查，其补丁给出因果顺序论证。两者本轮阅读了 diff，未重新运行旧版/新版测试，不能说已经由我们复现或证实被某个定理排除。

这里真正的难点是**实际持久 journal、幽灵历史和外部可见调用**三者的关系；不能把实际 journal 原样复制成 ghost log 就算完成 refinement。服务器持久化与通知合同仍在边界之外。用户程序若不确定，应定义 mismatch 的容许行为，不能把“用户永远正确且所有调用都匹配”当作前提，进而消掉希望证明的错误检测。

pilot：选择 run + notifications + eager/lazy 读取中的一条完整路径，写独立小模型并做有限检查；证明真实 VM 的返回值与发出消息；把固定版本替换进一个官方 SDK，运行真实 Restate server 下的重放/重启负载。Jepsen 可作系统背景，不能自动归功于 SDK 核心证明。

## 5. 其余候选如何定位

### SCTP 与 ureq-proto

SCTP 的旧 reset 重放破坏复用 stream 的 [PR #30](https://github.com/algesten/sctp-proto/pull/30)，以及 reset 序列化的 [PR #54](https://github.com/algesten/sctp-proto/pull/54)，比泛泛的 issue 数更能支持方法价值。验证范围应包括 reset 和 PR-SCTP；否则删除了最有意义的复杂性。TSN/SSN 是有限序号，不能把自然数模型下的单调性直接套在回绕机器整数上。

旧报告约 4.8K code LOC 与独立调研约 6.3K 物理行核心并不矛盾；但整个 crate 约 12K 物理行，codec 和队列语义须单列。现实采用主要经 str0m；关于可能改用 dcSCTP 的 issue 是继续核对的维护风险，不能混算不同 SCTP fork 的使用量。

ureq-proto 的优势是边界和实际替换路径均清楚；Hugging Face hf-hub v0.5.0 的 manifest 依赖 ureq 3，为模型下载提供具体工作负载。[hf-hub manifest](https://github.com/huggingface/hf-hub/blob/v0.5.0/Cargo.toml)。但必须在每次 read 返回时连接应用可见字节，而非只在整个 HTTP message 结束时证明；否则恰好漏掉流式实现价值。

### TiKV 与 Crucible

两者不能仅靠系统名气优先启动。

TiKV classic 2PC 的确值得继续，但要先证明选定配置的可达路径不依赖被排除的共享状态，并写清 scheduler/latches/持久化合同。排除 async commit、1PC、in-memory pessimistic locks 会影响覆盖和负载代表性，不能把关闭优化后的结果称为验证当前 TiKV 的主要事务功能，也不能直接声称与 raft-rs 证明无缝组合。

Crucible 已复核 `310808d1207b993932e6d0e45a6535d7d1af3ccd` 的同步 `apply` 与原子字段。其 flush、快速确认、live repair 很适合系统论文，但全局“同时至多一个 active Upstairs”“repair 后所有 replica 全盘相同”都需要根据分区、并发写和故障模型重新精确定义。建议目标是已完成 flush 的持久历史在允许故障下不被错误修复覆盖。只验证 Upstairs 并信任整个 Downstairs 满足复制安全，会使结论过弱。[固定源码](https://github.com/oxidecomputer/crucible/tree/310808d1207b993932e6d0e45a6535d7d1af3ccd/upstairs/src)。

### MQTT、Trust Quorum、其他

MQTT 独立调研保存了可运行的 Subscribe packet-id 复用复现，属于已知问题的重现。round3 的另两个 probe 仍需核对实际 event-loop 可达性、合法重传场景和 packet event 是否等于业务交付。不能把同一 incoming packet 被暴露两次直接认定为端到端 QoS2 违规。

Trust Quorum 是解锁秘密分享/重配置，不是独立替代 Raft 的 consensus。它的价值在作者模型与工业实现之间的连接；“广泛使用”和真实 Linux 性能评测不如 ureq/Timely 直接。现有模型的消息选择限制与全局 Nexus 依赖见独立报告，不能因为模型来自作者就忽略。

Temporal 比 Restate 更有生态影响，但总表“每个 Temporal SDK”表述过强，Go/Java 不能无依据算入该 Rust 核心。IBC 的顺序 handler 和跨链历史证明值得保留；上游长期停滞是明确减分。Helios 适合作为规范到代码的较小对照，但不能仅因为它是单节点验证器就说不存在 safety 价值。

其余因真实共享状态、规模或影响面被排除的候选，当前无充分理由上调。differential/Readyset 等“功能正确性不是 safety”的排除措辞应修正；这不意味着其整个实现因此适合本篇。

## 6. 论文组合应证明什么

最理想组合是：raft-rs 的共识/日志，Timely 的进度协调，再加一个外部标准驱动的 SCTP 或 HTTP 实现。它同时区分协议家族、规范来源和实现复杂性；Restate 可提供第四种不同的历史重放机制，但不必为凑数量牺牲证明闭包。

每个 pilot 必须交出同样五项：独立抽象安全合同；明确代码与可信边界；至少一条复杂实现路径的完整 refinement；历史 bug 的旧版失败/修复版通过证据；替换进实际系统后的基线对比。ghost 被擦除不等于零性能回归，移植改动、数据结构替换和新增 runtime checks 都要实测。

“全部证通”的结论应是参数化定理、功能覆盖、明确假设与实测性能。“证不通”则分为可执行安全反例、模型/实现版本不匹配、缺失环境合同、验证器能力/证明工程限制。只有第一类可以直接构成 bug 证据；有限模型检查通过或 SMT 超时本身都不支持更强结论。

方法价值的关键证据是：**真实优化仍保留，规范仍独立抽象，所有实际可见行为都被连接，且复杂映射的证明代价可交代。** 传统 refinement 并非理论上不能表示 batching；本篇要展示的是我们如何使这种真实代码证明可操作、可组合和可维护。
