# Rust 单线程协议 case study 独立筛选

调研日期：2026-09-30。目标：OSDI；多线程验证不纳入本篇论文。

本轮没有读取仓库中已有的 case-study 调研结果。重新检索了一手资料，并在临时目录克隆、固定了 14 个仓库版本。版本、规模明细、下载量快照见 [evidence.json](evidence.json)。这是选型调研，不是这些候选的完整代码审计、证明或性能评测。

后续应用户要求阅读 round3/round4 后，另写了[综合复评](round3-round4-review.md)：新增核对 Timely、Restate 与 Crucible，并调整优先级。下面保留独立调研时的原始判断；最新选型建议以综合复评为准。

## 1. 决策建议

**不要现在就宣布某个新案例满足全部九条。建议先做两个短期可行性实验：`ureq-proto` 和 Oxide Trust Quorum。另将 `sctp-proto` 列为高价值挑战候选，Quinn Streams 列为具有更强生态影响的替代候选。**

- `ureq-proto`：目前边界最干净，规模、维护、独立标准和替换运行路径比较均衡。风险是 OSDI 案例深度：必须证明跨分块、跨调用的消息与应用输出正确性，不能只证明 parser 不 panic。
- Trust Quorum：最能提供“作者原有模型 → 真实工业实现”的证据，产品意义强。但全局安全涉及 Nexus；已有模型还限制消息选择。真实评测条件也比普通 Linux 服务苛刻。它是有条件的主案例候选。
- `sctp-proto`：本轮发现的生产 bug 故事最契合方法价值——旧 reset 请求重放会删除复用同一 ID 的新流。维护活跃，但整个 crate 约 12K 物理行，必须核算实际证明依赖闭包，并处理 `Arc`/`Bytes` 边界。
- Quinn Streams：生态影响很强，流状态、重组、流控与 packetization 很适合研究；但不能把约 3K 行流模块的结果写成整个 QUIC 已验证。
- `rumqttc`：非常好的小型 bug/方法实验，已经在固定版本复现 Packet Identifier 冲突；上游维护不确定，不建议目前把论文主案例押在它上面。

如果只能先投入一个工程实验，选 **ureq-proto**。如果优先寻找最有说服力的工业论文故事，先调查 **Trust Quorum 的评测资源与 Nexus 边界**，同时做 **SCTP 的 reset/reuse 小证明**。这是不同风险偏好的选择，不是所有条件都已通过的排名。

### 九条标准逐项筛选

“条件”表示仍有明确阻碍或待验证问题；“待做”表示不能靠调研替代实际实验。规模采用下文统一口径。

| 候选与限定范围 | 1 代码形态 | 2 safety | 3 spec | 4 规模 | 5 影响/维护 | 6 真实评测 | 7 bug | 8 既有验证 | 9 组合价值 |
|---|---|---|---|---|---|---|---|---|---|
| ureq-proto HTTP/1.1 client + body/framing | 核心源码符合，依赖接口待审 | 强，须含实际输出 | RFC；形式模型待写 | 约 4K；整个 crate 5.1K | 强、活跃 | 替换 ureq 依赖；待跑 | 有 issue、修复 PR | 未发现代码级证明 | 标准来源，区别于共识 |
| Oxide Trust Quorum protocol | Sans-I/O 核心符合 | 强，条件化于 Nexus/持久化 | 原作者 TLA+，须修订调度抽象 | 核心 4.2K；全局闭包显著更大 | 真实产品、活跃 | 需 Helios/真实 sled-agent 等；未落实 | 已找到系统问题，尚缺核心 safety 反例 | 模型检查已存在；未发现代码级证明 | 作者模型，工业重配置 |
| SCTP 流生命周期/重组/reset | 逻辑顺序，`Arc`/`Bytes` 条件 | 强，旧请求不能影响新流 | RFC 9260 + 6525；模型待写 | 主要模块约 6.3K，依赖尚未全计；全 crate 12K | 实际下游、活跃 | str0m 数据通道；待跑 | 有生产影响的已合并修复 | 未发现代码级证明 | 传输/流复用，标准来源 |
| Quinn Streams + buffers | 子模块顺序；整个 proto 不符合 | 强，协议/交付/流控 | RFC 9000；模型待写 | 种子范围 2.9K；全 proto 22K | 很强、活跃 | libp2p QUIC 等；待跑 | 有具体流状态 issue | 未发现代码级证明 | 传输，标准来源 |
| rumqttc MqttState + 顺序会话逻辑 | 状态核心符合；async 层有协议逻辑 | 强，不能扩大为应用事务 exactly-once | OASIS MQTT；模型待写 | 两版 state 合计 1.2K；含会话后扩大 | 使用广；维护风险明显 | 替换 client，连真实 broker；待跑 | 本轮已复现核心违规 | 未发现代码级证明 | 消息会话，标准来源 |
| Tendermint light-client verifier | **当前含 unsafe impl，不通过** | 强 | 论文 + 作者 TLA+/MBT | verifier 2.1K，不含调度与类型闭包 | Hermes 使用；版本更新慢 | relayer 路径可行，未跑 | 强：错误计票接受无效 commit | 已有模型/MBT，未发现全代码证明 | 故障模型不同，仍与共识相关 |

本轮没有为任何候选保证“几个月必定完成”或“性能必定不下降”。这两条需要 pilot 和最终评测，不能从 LOC 或 ghost erasure 推出。

## 2. 口径：什么才算可验证的单线程核心

审查的是实际执行协议转移的代码及其依赖，而不是 README 上的 Sans-I/O 标签。

1. 单一所有者、`&mut self`、输入/输出队列通常是良好边界。
2. 多个节点并发发送消息不等于共享内存多线程验证；宿主可以并发运行，单个被证明核心仍顺序调用。
3. 不能把协议相关的 shared mutable state 或异步决策搬到“host”然后直接假设正确。尤其是重连、持久化确认、提交判定、实际发送和应用交付。
4. 本文“核心源码符合”表示检查的生产源码没有直接出现 unsafe 实现、原子变量或跨线程共享协议状态；**不是依赖树已经全部验证**。标准容器、日志、密码学、编解码都需列明接口与可信边界。
5. `Arc<Config>` 与 `Arc<Mutex<ProtocolState>>` 风险不同，但不能因为前者只读就悄悄忽略用户的禁用条件。SCTP/Quinn 的直接 `Arc` 以及 `Bytes` 的共享存储需要明确处理；若必须保留共享所有权/原子实现而无法隔离于证明外，则该范围不满足本篇要求。改成拷贝也必须重新评测，不能预设零开销。

**规模口径**：记录排除独立测试目录、常见尾部 `#[cfg(test)] mod ... {}` 后的物理行，仍含注释、文档、少量测试辅助项。它是初筛尺度，不是 executable SLOC，也不是完整证明闭包。不能把它与 raft-rs 的“6K”在不同计数口径下做精确比例比较。

## 3. ureq-proto：风险较低的完整协议核心候选

源码：[固定版本 bd8ec535](https://github.com/algesten/ureq-proto/tree/bd8ec535c6567ab59683446b18fd6c36748afb16)。仓库 HEAD 日期 2026-09-16；crate 0.6.4 发布于同日。crates.io 快照：ureq-proto 累计约 9654 万次下载，ureq 约 2.14 亿次。下载量包含 CI 和重复下载，不是用户数。

### 范围与代码形态

`src/client/`、`body.rs`、`chunk.rs`、`parser.rs` 及支持类型。整个 client+server crate 初筛约 5082 行；去掉 server 约 3918 行。源码 `#![forbid(unsafe_code)]`，所读协议模块没有直接原子/锁/async。状态通过 `Call<State>` 和输入输出字节切片推进。

ureq 的 [Cargo.toml](https://github.com/algesten/ureq/blob/main/Cargo.toml) 直接依赖 ureq-proto，并只启用 client feature。**client 有现成的生产替换路径；server API 的存在不等于已证实同等生产使用。** `http`、`httparse` 等依赖的语义与安全接口仍需建模。

### Safety 与抽象 spec

来源：[RFC 9112](https://www.rfc-editor.org/rfc/rfc9112.html)，HTTP 状态语义辅以 [RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html)。建议抽象状态只包含请求/响应关联、消息体内容、结束状态、连接可复用性等，不出现 Rust typestate 名字和具体缓冲布局。

目标安全性质：

- 对应用暴露的 body 字节必须来自当前响应，顺序正确，不能越过消息边界。
- 消费输入的数量与实际交付内容一致，不能重复或跳过应用字节。
- 中间 1xx 响应不能被误当成最终响应；协议升级后的连接不能返回普通 HTTP 连接池。
- 返回“消息完成/可复用”时必须满足相应 framing 条件。

有限实例可限制连接数、消息数、body 字母表和长度来做模型检查；真正代码证明应参数化于有限但任意消息长度，并覆盖机器整数的边界。标准是来源，**可模型检查的 TLA+ spec 仍需我们写**。

### 为什么适合 ghost log

一次 read 可能只消费 chunk header、消费部分 body，或者跨多个 chunk；一次完整消息也会跨多次调用。ghost witness 可以记录完整逻辑消息/连续交付片段，把缓冲复用、分块与调用边界留在映射中。

但不能只在“整个响应读完”才连接应用输出。应用能够提前观察 partial body；必须在真实 read 返回时证明其内容。如果 spec 只允许一次性交付整条响应，要定义清楚投影或流式观察关系，不能隐藏已发生的部分交付。

### Bug 证据与结论路径

- [ureq #1137](https://github.com/algesten/ureq/issues/1137)：未请求的 100 Continue 后接 200 导致 panic；[修复 #1139](https://github.com/algesten/ureq/pull/1139) 升级 ureq-proto。属于状态推进/调用契约问题，不只是语法 parser。
- [ureq-proto #9](https://github.com/algesten/ureq-proto/issues/9)：不完整的 302 被提前接受，遗漏后续 Set-Cookie；[修复 #10](https://github.com/algesten/ureq-proto/pull/10)。与输入分段后结果应一致的性质直接相关。
- [#34](https://github.com/algesten/ureq-proto/issues/34)、[修复 #35](https://github.com/algesten/ureq-proto/pull/35)：非法状态码导致 panic，partial 路径还可能错误报告 200。可作补充，不适合作为整篇的主安全故事。

当前 `client/recvresp.rs` 仍有显式 `allow_partial_redirect` 兼容路径。严格 RFC spec 与这一行为可能不一致：应报告真实不一致、修复它，或把明确的兼容模式作为单独合同。不能默认关闭它却不披露，也不能把 spec 改写成现有代码的每个分支。

全部证通：可以主张在明确 HTTP 模式下，工业实现的流式读写、分块与应用可见消息保持规范安全。证不通：若得到可执行 trace，区分协议违规、兼容行为和工具限制；不把 SMT timeout 称为 bug。

### 真实评测与 OSDI 风险

用验证版 crate 替换真实 ureq client，向真实 HTTP server 发请求；负载含持续连接、小响应、大文件上传下载、chunked、1xx、重定向和截断响应。报告吞吐、CPU、分配数、尾延迟；另用本地可控服务器重放已知 bug。不要用外网 RTT 掩盖回归。

主要弱点：它已经有清晰 typestate，若只验证“一状态一分支”或基本解析器，很难体现 ghost-log 的必要性。pilot 必须覆盖跨调用、跨 chunk 的输出对应，并验证集成到 ureq 的复用/完成契约。

## 4. Oxide Trust Quorum：工业与 spec 来源最强，边界最需小心

源码：[固定版本 888be08e](https://github.com/oxidecomputer/omicron/tree/888be08e840aa54155ac4e217e519d467834fb1a/trust-quorum)。依据包括 [RFD 238](https://rfd.shared.oxide.computer/rfd/0238)、[协议实现跟踪 #8965](https://github.com/oxidecomputer/omicron/issues/8965)、[产品发布说明](https://docs.oxide.computer/release-notes/system)。发布说明已经介绍 enhanced trust quorum 及 sled replacement，不只是纸面协议。

### 范围与实际规模

`trust-quorum/protocol/src` 约 4163 行，明确 no-I/O。核心 `Node`、`CoordinatorState`、`NodeCtx`、持久状态和校验模块没有直接 unsafe/atomic/锁/async。逻辑包含初始化、prepare/commit、成员重配置、share 恢复、落后节点推进、重启与旧协议升级。

但 **4.2K 不是整个产品安全闭包**。实际决定 reconfiguration/commit 的 Nexus 逻辑在核心之外：

| 额外路径 | 全文件物理行，含测试/注释 | 为什么相关 |
|---|---:|---|
| `nexus/src/app/trust_quorum.rs` | 484 | API 与配置构造 |
| `nexus/src/app/background/tasks/trust_quorum.rs` | 883 | 推进 prepare/commit |
| `nexus/db-queries/src/db/datastore/trust_quorum.rs` | 2582 | DB 中的配置/提交状态 |
| `trust-quorum/src/task.rs` | 2434 | 真实持久化、发送与调用时序 |

这些不能全部作为“不相关 I/O”删掉。可以验证顺序节点核心，显式假设抽象 Nexus 和 storage contract；若要主张整个重配置系统安全，还需要覆盖相关顺序决策与集成契约，工作量明显增加。

### Safety 与原作者模型

现有 [TLA+ 模型](https://github.com/oxidecomputer/omicron/blob/888be08e840aa54155ac4e217e519d467834fb1a/trust-quorum/tla/trust_quorum.tla) 和 [cfg](https://github.com/oxidecomputer/omicron/blob/888be08e840aa54155ac4e217e519d467834fb1a/trust-quorum/tla/trust_quorum.cfg) 包含配置一致性、确认 commit 的节点确实已 commit、已提交节点有 share 等安全不变量。cfg 为 5 节点、MAX_EPOCH=3、有界 crash；另有 `AllNodesUnlock` 活性性质，本篇不能宣称证明它。

**独立发现的重要限制：`Recv(valid(_))` 用 `CHOOSE` 固定选取一条合法消息，而不是让任意合法消息都可被接收。** 模型注释明确是状态空间优化。换节点的 nondeterminism 不自动等价于同一节点上任意消息顺序。

因此不能直接说“把作者模型的有限检查升级成任意执行的代码证明”。至少需要：

1. 保留作者协议语义与安全性质，但把接收调度泛化到真正的 nondeterminism；或证明所用约简保留相应 safety。
2. 将有限 cfg 参数与抽象协议参数分开，不把 5 节点/3 epoch 写进代码定理。
3. 核对固定配置序列、coordinator 选择、Nexus 行为、crash/persist 边界是否也是限制。
4. 先对泛化后的模型做有限模型检查，再尝试归纳证明与代码 refinement。

这不是为了迁就代码削弱 spec，而是移除原模型的探索限制；应保存原模型与修改 diff，明确每项修改的语义影响。

可额外研究“向请求者释放 share 时满足该 epoch 的成员资格”“不同 epoch 的 share 不混用”等 safety，但不能把它们伪装成现有六个 invariant 已经包含。密码学保密性、真实物理攻击防护也不能由离散状态机证明直接推出。

### 方法价值、bug 与评测

一条实际消息可能触发 share 收集、配置推进、多个输出和持久状态更新；节点的暂态操作状态与稳定配置分离，适合开放 ghost segment。必须把 durable state 与消息实际释放关联起来。`task.rs` 有先保存状态再发送的约定，这是需要检查/约束的集成边界。

已找到的问题：

- [#11050](https://github.com/oxidecomputer/omicron/issues/11050)：Nexus 可能将尚未 committed 的配置按可能已提交处理，导致重试受阻；来自真实客户问题的重现实验。**位置在 Nexus，不是 4.2K 节点核心；目前证据主要是成员/重试判定错误，不足以声称发生 secret 泄漏或两个冲突 commit。**
- [#9815](https://github.com/oxidecomputer/omicron/issues/9815)：宿主未调用清除 secret/key cache 的接口。属于端到端生命周期，不能用只证明 Node 来宣称解决。
- 其他初始化失败、重试、unlock 挂住不能自动转成我们能证明的 safety bug。

因此第 7 条目前只达到“真实系统出过相关问题”，**尚未取得节点核心目标性质的强反例**。这是入选前明确缺口。

评测应替换 Omicron 的 protocol crate，在真正 sled-agent 的 rack bootstrap、重配置、key rotation 工作流里测延迟、CPU、内存、I/O。按照 [Omicron 运行文档](https://github.com/oxidecomputer/omicron/blob/888be08e840aa54155ac4e217e519d467834fb1a/docs/how-to-run.adoc)，Linux/macOS 支持的是模拟 sled-agent；真实 sled-agent 路径需要 illumos/Helios，可使用普通服务器配 SoftNPU，并非必须购买整机架。但模拟 cluster/proptest 不能独自满足真实系统评测要求。

全部证通：从作者模型到实际节点代码的参数化安全证明，带明确 Nexus/storage 合同。证不通：若在上述外层发现问题，应扩大顺序逻辑范围或降低定理边界；不能把外层 bug 归功于未覆盖的核心证明。

## 5. sctp-proto：最强的已知生产 bug 故事

源码：[固定版本 4f36eb81](https://github.com/algesten/sctp-proto/tree/4f36eb81016b9a15d22e7a6d4bb68bb53b7f2ae9)。HEAD 2026-09-27；0.10.5 发布 2026-09-18；累计约 307 万次下载。其 [README](https://github.com/algesten/sctp-proto) 说明由 str0m 维护，其他用户包括 ex_sctp；当前 [str0m Cargo.toml](https://github.com/algesten/str0m/blob/b8f13c14e122d641cdf24e890e91385884844d22/Cargo.toml) 直接依赖 0.10.5。

### 代码范围与硬条件

它是确定性的 sans-I/O SCTP，`#![forbid(unsafe_code)]`。但 Association/Endpoint 使用 `Arc<TransportConfig>` 等共享配置，payload 使用 `Bytes`，所以**不能按字面硬条件直接判定全 crate 合格**。

`association/mod.rs` 约 4.35K 行，stream、state、timer 和三个 queue 加起来使主要状态逻辑约 6.3K；再加 packet/chunk/param/config，整个生产源码初筛约 12K。单独抽 reset 的若干函数不等于完整独立协议：reset 与收到的 DATA、TSN、重组、未读应用消息、输出事件存在耦合。

建议候选范围是“有序/无序消息交付、分片重组、流 reset/reuse 生命周期”；首先算清与握手、计时器和 retransmission 的依赖闭包。拥塞性能不作为定理目标，但如果其代码会影响所证明的状态转移，也不能任意跳过。

### 独立 spec 与安全性质

来源：[RFC 9260](https://www.rfc-editor.org/rfc/rfc9260.html) 的 SCTP 消息语义，以及 [RFC 6525](https://www.rfc-editor.org/rfc/rfc6525.html) 的 stream reconfiguration。抽象状态是 association、流的代际、消息序列、reset 请求/确认；避免把实现的 quarantine map、队列、缓存一一搬入 spec。

目标：旧 reset 只能作用于它对应的流代际；同一操作的重传不能再次破坏状态；完整交付的消息必须属于正确流/代际且由正确分片构成；报告 reset 完成时不能遗留会污染新代际的旧数据。

序号回绕不能忽略。不能在无限运行下，把有限 TSN/SSN/请求编号假装成永不复用的自然数；需要证明映射的代际判定或明确协议关于有效窗口/旧包寿命的假设。

### 强 bug 证据

[PR #30](https://github.com/algesten/sctp-proto/pull/30) 于 2026-03-17 合并，描述的有限执行是：

1. 对流 1 处理 reset 请求 N，删除旧流并回确认。
2. 应用复用 ID 1，创建新流。
3. 网络重传 reset N。
4. 旧实现再次删除 ID 1，从而删除新流。

报告明确说影响生产 WebRTC 数据通道，并破坏 Polkadot light client 的 block-announces 通道。这个生产影响目前依据作者的 PR 描述，**本轮没有独立重现其生产部署**。PR 有重放数据包的回归测试，比泛泛的 panic 报告有力。

[PR #54](https://github.com/algesten/sctp-proto/pull/54) 于 2026-08-06 合并，进一步处理 reset 请求串行化、流代际隔离、过期确认和 pending DATA。它说明当前实现已经积累了与简单规范结构不一致的真实复杂性。

这正是我们需要的案例：把多个实现阶段、队列与延迟事件映射成抽象 reset/交付步骤，同时把应用可见事件纳入证明。无需把所有实现结构加进抽象 spec。

### 实验与结论

真实替换：在 str0m 中使用验证版 sctp-proto，与浏览器的数据通道交互；批量消息、分片、大消息、快速关闭重开，施加丢包/重排/重复包。测应用吞吐、尾延迟、CPU 和分配，保持 DTLS、浏览器、网络与其他配置一致。Lookback 使用 str0m 不能自动推出它使用数据通道；生产 data-channel 证据应独立引用上述 PR 或具体下游。

全部证通：工业 SCTP 流生命周期在乱序/重传/复用下满足标准安全语义。证不通：复现 #30 的旧版本，证明修复版排除了相应有限坏状态；若当前版本出现新 trace，先检查是否违反标准的序号/有效窗口假设，再归类 bug。

停止条件：若证明边界必须包括整个 12K crate，或者只能通过改变 Arc/Bytes/队列布局大幅改写性能路径才能移植，就不再把它作为数月内的低风险案例。

## 6. Quinn Streams：强生态，必须诚实限定子系统

源码：[固定版本 ffa809c2](https://github.com/quinn-rs/quinn/tree/ffa809c223efc7aeae2882f4b13233effcb19d39/quinn-proto/src)。HEAD 2026-09-28；quinn-proto 0.11.18 发布 2026-09-14；累计约 3.35 亿次下载。[rust-libp2p QUIC 的 manifest](https://github.com/libp2p/rust-libp2p/blob/master/transports/quic/Cargo.toml) 直接依赖 Quinn/quinn-proto，能够落到具体真实系统。

quinn-proto 是确定性无网络 I/O 核心，但全 crate 初筛约 22K 行，包含直接 unsafe 转换、Arc 配置、Mutex token cache。**整个 quinn-proto 不通过当前硬条件。**

可候选的是 `connection/streams/{state,send,recv,mod}.rs` + `assembler.rs` + `send_buffer.rs`，约 2938 行；还需 range_set、帧类型、flow-control、调度/连接调用点等。该局部源码没有直接 unsafe/atomic/lock，仍依赖 Bytes 等库；不能只用 grep 零命中宣称传递依赖全部合格。

来源：[RFC 9000 §2–4](https://www.rfc-editor.org/rfc/rfc9000.html#section-2)。建议抽象为流 ID、状态、字节区间、最终长度、交付历史和 credit，不含具体 packet 数、buffer 链或 retransmit 队列。

Safety：ordered read 不跨洞、重复片段不重复交付、final size 保持一致、credit 计算不重复计费或越界、取消/reset 后的状态与错误报告合法。对恶意发送者，不能笼统承诺交付的是某个诚实应用原始 payload；需要分别定义双方遵循协议时的数据正确性，以及任意合法解码帧输入下的接收方安全。

方法价值来自一次 packet 包含多个 frame、一个 frame 跨多个读取、ACK/retransmit 改变 buffer 而不改变逻辑字节流、ordered/unordered 模式与复用。真正发送的 frame 和读取返回的字节都必须受证明约束，不能只证明内部计数器。

Bug：[#966](https://github.com/quinn-rs/quinn/issues/966) 的 RESET_STREAM 大 final offset 导致 panic；[#2650](https://github.com/quinn-rs/quinn/issues/2650) 报告超出流 ID 范围的 STOP_SENDING/MAX_STREAM_DATA 被忽略而未返回协议错误。后者是规范符合性证据，不能写成已发生数据损坏。二者都应先建立精确历史版本和回归 trace；本轮未运行复现。

真实评测可替换 libp2p 的 QUIC transport 所用 crate，跑真实多流传输与取消/重开负载，配网络故障注入。仅运行 quinn 自带纯模拟 test 不够；本轮也没有证明 API/ABI 或性能等价。

全部证通：可以写“实际 Quinn 的 QUIC stream subsystem 的代码级安全 refinement”，不应写“整个 QUIC/TLS 已验证”。证不通：区分 RFC 接收规则违规与内部 buffer 映射错误；若依赖闭包扩到 Connection 的大部分代码，重新评估规模。

## 7. rumqttc：已复现 safety bug，维护风险使其降级

源码：[固定版本 e886a788](https://github.com/bytebeamio/rumqtt/tree/e886a788935d1b78a666b45124b9036cd6d14002)。HEAD 2026-05-01；最新稳定 0.25.1 发布于 2025-11-21；累计约 860 万次下载。[Bytebeam uplink](https://github.com/bytebeamio/uplink/blob/master/Cargo.toml) 直接依赖 rumqttc；[#942](https://github.com/bytebeamio/rumqtt/issues/942) 也有产品 SDK 用户报告。

### 边界和 spec

MQTT 3.1.1 `state.rs` 测试前约 502 行，v5 约 684 行；没有直接 unsafe/atomic/锁/async。`MqttState` 用单一可变状态和队列处理输入。时钟由内部 `Instant::now()` 获取，可以通过宿主注入建模。

**协议会话不是只有这两份文件。** reconnect 时 `pending`、session_present、clean、批量读写和 flush 位于 eventloop/framed。若证明跨重连的性质，就要把其中顺序协议决策提取/验证，保留宿主 async I/O；不能把全部剩余逻辑假设正确。payload 使用 Bytes，需列明依赖语义。

来源：[OASIS MQTT 3.1.1](https://docs.oasis-open.org/mqtt/mqtt/v3.1.1/os/mqtt-v3.1.1-os.html) 与 MQTT 5。抽象状态是 session、未完成事务、Packet Identifier 的占用关系、QoS 阶段、应用交付历史，不含向量下标、bitset 或 collision 临时槽。

合适 safety：未确认事务的 ID 不被其他事务复用，ack 不完成错误事务，QoS 2 重传不造成重复的协议级交付，只有正确阶段发出对应 ack。QoS 1 允许重复；QoS 2 也不能直接推出外部数据库操作、跨进程崩溃事务的 exactly-once。

### 本轮运行的复现

对应 [issue #1057](https://github.com/bytebeamio/rumqtt/issues/1057)。在固定版本用真实公开 `MqttState` API 运行 [mqtt-pkid-repro.rs](mqtt-pkid-repro.rs)：

```text
three SUBSCRIBEs, no SUBACK, packet IDs = [1, 2, 1]; publish inflight = 0
```

`max_inflight=2`，连续发送三个订阅，中间没有 ack。第三个订阅重用了仍未确认的第一个 ID。这是明确有限前缀的安全违反。这里只使用订阅，publish inflight 一直为零，源码 eventloop 的 publish inflight gate 不能排除这条输入序列。

本轮复现是核心 API 级，不是已经做了 broker 端到端抓包；没有声称找到新 bug。issue 中更多影响推断没有全部复现。

复现方法：在一个独立 Cargo 项目中把 `rumqttc` path 指向上述 checkout 的 `rumqttc/`，关闭默认 TLS feature，将附带文件作为 `src/main.rs`，执行 `cargo run`。本轮使用的依赖声明为：

```toml
rumqttc = { path = "../rumqtt/rumqttc", default-features = false }
```

其他证据如 [#664](https://github.com/bytebeamio/rumqtt/issues/664) 涉及 reconnect 后收到 PUBREL 被当成 unsolicited 并断连。它可以帮助发现 session 合同问题，但其“不断重连/无法完成”后果不能作为已证明活性的故事。

### 为什么不直接选作主案例

[#942](https://github.com/bytebeamio/rumqtt/issues/942) 讨论维护路线；[#1029](https://github.com/bytebeamio/rumqtt/issues/1029) 因 PR 积压建立 rumqttc-next fork。结合最后发布和主分支提交时间，这是实质维护风险，不能只用下载量掩盖。也不能把旧项目用户自动算成 fork 用户。

如果继续：替换真实 client，连接 Mosquitto/EMQX 等真实 broker，用 Bytebeam 风格遥测、批量订阅/重订阅、延迟 ack 和重连负载。优先 MQTT 3.1.1，明确不宣称同时 cover 全 MQTT 5。

全部证通：优化后的队列/bitset/批处理保持 MQTT session safety。证不通：用已复现 trace 说明原代码违反标准，修复后证明不再发生；不能通过限定“订阅数永远不超过 ID 空间且已 ack”消掉正常运行中的反例。

## 8. 未进入主 shortlist 的方向

| 项目 | 本轮证据与淘汰/降级原因 |
|---|---|
| smoltcp | [seL4 2023 报告](https://sel4.systems/Summit/2023/abstracts2023.html) 已报告用 Kani 验证 TCP 逻辑/报文格式；[S&P 2024 poster](https://sp2024.ieee-security.org/downloads/SP24-posters/sp24posters-final3.pdf) 验证实际 Ethernet/IP/部分 UDP 和辅助结构。不是整个 TCP/IP 已证完，但不能声称未做过代码级验证。按第 8 条严格口径排除；若未来允许“从局部 bounded verification 到端到端 unbounded proof”，可重新考虑。 |
| Tendermint light client | [verifier voting_power.rs](https://github.com/cometbft/tendermint-rs/blob/a2aa5bffcb2a2b62f775ba0c150819ff3341f881/light-client-verifier/src/operations/voting_power.rs) 194–195 行直接 unsafe impl Send/Sync。不能按原样通过第 1 条。若后续能移除并证明接口不受影响，可以重新评估，但当前不算已通过。 |
| iroh-gossip | proto 约 2640 行，HyParView/PlumTree 论文来源，代码形态很好；但主要协议价值是传播/连通/收敛。当前消息去重表有时间过期，不能承诺无限期 at-most-once。仅证明无伪造消息或局部集合不变量，OSDI 主案例的语义力度不足。维护活跃，不是因停更淘汰。 |
| rust-crdt | 所克隆仓库 HEAD 停留在 2024-05-06；组合价值以 CRDT 收敛为主，与本篇安全范围不贴。代数一致性可写成 safety，但不能因此把整个收敛目标换名纳入。 |
| h2 | 真实 `src/proto/streams/streams.rs` 核心使用 Arc<Mutex<Inner>> 和共享 send buffer。不能直接当作只需搬走外层 runtime 的单线程核心。 |
| lapin | channel/consumer 状态使用 Arc<Mutex<...>>；整个 AMQP client 不是现成的独占顺序状态机边界。 |
| Steno | 工作流执行和 SEC API 大量 async 与共享执行上下文。只验证 saga log 的小状态机可能可行，但不等于把真实 saga executor 的主要安全性质覆盖了。当前不作为低风险候选。 |
| rustls | 会话缓存等存在共享锁状态，完整 TLS 证明需要更大的密码学/握手边界；截一个单连接 fragment 会引入严重 scope 问题。没有把安全审计或使用已验证密码库误称为整个 rustls 代码证明。 |
| Renet | 当前核心初筛未见直接 unsafe/atomic/锁，形态可能可做；但本轮没有形成与标准来源、具体生产 safety issue、工业负载三者同时匹配的证据链。暂不优先，不能仅凭“Bevy 网络库”就填满九项。 |
| 整个 str0m | 是实际使用的 Sans-I/O WebRTC，但多个协议组合太大。优先其 SCTP 子系统，不能把整个媒体栈的采用量、bug 与局部证明不加区分地归在一起。 |

Tendermint 的正面证据仍值得保留：[论文 A Tendermint Light Client](https://arxiv.org/abs/2010.07031)、[模型/测试说明](https://docs.rs/crate/tendermint-light-client/0.40.4)、[Hermes 实际依赖](https://github.com/informalsystems/hermes/blob/master/crates/relayer/Cargo.toml)。[#282](https://github.com/cometbft/tendermint-rs/issues/282) 曾因计入 nil votes 而接受不该接受的 commit，是真 safety；[#650](https://github.com/cometbft/tendermint-rs/issues/650) 是模型和代码对错误分类/检查顺序的不一致，不能等同于接受无效 block。若解除 unsafe 阻碍，它会是很好的备选，不过 verifier 单次纯检查本身对 ghost-log 的需求可能弱于带 bisection/cache 的完整 client。

## 9. 如何组合成 OSDI 证据

建议首先追求 **raft-rs + 一个标准驱动的传输/应用协议核心 + 一个作者模型驱动的工业协议**。不建议为了凑数量，再做两个与 Raft 很近的复制日志实现。

| 组合 | 它能回答什么 | 未解决的风险 |
|---|---|---|
| raft-rs + ureq-proto + Trust Quorum | 共识之外的流式消息；公开标准与独立作者模型两类来源；不同实现/规范边界 | HTTP 案例深度、TQ Nexus 与真实评测 |
| raft-rs + SCTP + Trust Quorum | 乱序/重传/流复用，带强生产 bug；工业重配置 | SCTP 闭包与共享数据依赖、TQ 评测 |
| raft-rs + Quinn Streams + Trust Quorum | 高采用率 QUIC 子系统，分片/批处理/flow control | 必须诚实限定子系统；双方证明工作量 |
| raft-rs + ureq-proto + rumqttc | 两个易替换运行的标准实现，工程成本较低 | 标准虽不同但 spec 来源类别类似；MQTT 维护；工业协议深度较弱 |

Quinn 与 SCTP 通常二选一：都做不一定能获得与成本成比例的协议多样性。HTTP 与 MQTT 也不能只因协议名字不同就算完全独立的贡献证据。

OSDI 叙述的重点应是：**保留原实现有意义的优化和真实 API/效果，对来源独立的抽象规范建立代码级安全保证。** 不需要声称传统 refinement 在理论上做不到；要具体展示每个案例的原始函数边界、抽象步骤与观察边界为何错位，以及 ghost witness 如何承担它们的对应关系。

## 10. 入选前的短期验收与停止条件

建议每个 pilot 先限 1–2 周；这是资源分配建议，不是完成证明的工期承诺。

| 候选 | 必须交付的可审查结果 | 暂停投入的信号 |
|---|---|---|
| ureq-proto | 一份不含实现 buffer/typestate 的小 spec；跨两个 chunk/多次 read 的实际输出证明；一个历史 bug trace；替换到 ureq 可编译运行 | 只能证明 parser panic，或为了 RFC 简化删除主要兼容/流式路径 |
| Trust Quorum | 原模型调度约简分析与泛化 diff；安全不变量与 Nexus 合同；一次 persist→send/crash 的小证明；真实 sled-agent 评测环境可得 | 必须信任主要 commit 决策才能证明目标；只有模拟器；核心 bug 故事始终空缺 |
| SCTP | #30 的坏/好版本重放；reset/reuse 抽象 spec；一个代际隔离证明；闭包和 Arc/Bytes 方案 | 范围实际扩到整个栈；只能证明不 panic；须重写性能路径 |
| Quinn | final-size/RESET 和应用读取的统一合同；seed 模块调用闭包；libp2p 替换 build；一个可执行历史反例 | Connection/TLS 大部分都成为必需；实际 read/emit 不受证明约束 |
| MQTT | 附带 repro 的集成重放；共享 ID 池抽象；一次 clean/reconnect 保持性；上游维护方案 | 需要排除正常订阅流量才证通；维护已实质停止而无真实采用的继承项目 |

“证明失败”的论文结论必须区分：真实实现 bug、模型假设过强、标准允许但模型排除的优化、证明工具/工程能力不足。只有第一种且有满足环境假设的可执行反例，才能写为找到 bug。第二、三种需要有原则地修正规范或抽象关系并保留变更记录，不能把所有失败解释成方法有效。

性能方面，ghost erasure 只说明 ghost 状态本身可以不进入运行时，不保证移植后无回归。需要保持算法、数据结构、编译选项、依赖、负载一致，报告测量方差和预先规定的回归判据；编译运行时间、网络噪声和纯模拟性能不能代替真实系统数据。

## 11. 证据边界与 related-work 检索

本轮已完成：固定版本源码阅读、协议边界扫描、统一初筛规模统计、crates.io 快照、作者/RFC/标准与 issue/PR 阅读，以及一个真实 MQTT 核心 API 复现。

本轮未完成：候选的 Verus 移植、完整依赖审计、TLA+ 新模型和 TLC/Apalache 运行、历史 SCTP/Quinn/HTTP bug 的本地重放、任何替换后的真实性能评测。因此没有把“有 spec 来源”写成“模型已验证”，也没有把“能接入”写成“性能已确认”。

既有验证检索覆盖项目名与 `formal verification`、`Verus`、`Kani`、`formally verified` 等组合，并核对能找到的一手论文/作者说明。smoltcp 有明确代码级工作；Tendermint 有明确模型和 MBT。对 shortlist 其余项目，目前只能说 **未发现针对这些目标模块的公开代码级功能正确性证明**，不能证明不存在未公开或未被索引的工作。正式定稿前还应向维护者确认，并补查新发表的工作；本轮没有联系任何维护者。

所有最新版本、下载量与维护判断都以 2026-09-30 的快照为限。检索结果的缓存发布日期与实时 API 不一致时，版本和下载量采用 API，代码采用固定 SHA；正文中的动态下游 manifest 链接只证明本轮观察到的依赖关系。
