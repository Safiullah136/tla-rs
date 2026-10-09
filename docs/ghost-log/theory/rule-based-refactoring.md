# Ghost-log 的规则化重构与潜在价值

记录日期：2026-10-09。本文记录本轮关于方法价值、case studies 和证明重构的讨论，
供后续实现与 paper 定位使用。重构允许调整 log 的定义和证明组织，不要求保持当前接口。
下文区分已有代码依据、候选设计和待验证收益；它不是已经完成的框架或实施承诺。
理论语义与观察边界的背景见 [理论讨论](README.md)。

## 1. 目标与判断

**值得做，而且现有案例支持先抽取一个小框架。** 最有把握的收益，是把实现与规范之间
反复出现的连接工作变成固定纪律：如何记录效果、保留历史证据、关闭动作、分解 batch，
以及把局部证书接到系统结论。目标是让开发者知道每一步要提供什么，而不用为每个实现
重新设计整套辅助状态和全局证明。

这不等于“整个系统验证只剩几条 `log_wf` invariant”。数据表示、动作为什么合法、
实际 I/O 和持久化怎样对应规范，仍然有实质性的领域证明。应分别衡量：

- **证明构造成本**：开发者还需写多少定制证明，多少由模板生成或库提供。
- **人工语义审查范围**：哪些定义、外部契约和覆盖边界决定最终结论的含义。
- **框架的一次性成本**：通用规则本身的 soundness 证明，不能算作凭空消失。

目前没有足以支撑“大部分证明已自动化”或“显著减少了多少工作”的对照测量。

## 2. 为什么使用 log：可能的好处及其证据

### 2.1 定位在证明组织与复用，而非 refinement 的表达能力

允许辅助状态、历史变量、有限多步匹配和 reduction 的 refinement，原则上也可以表达
当前 log 方法完成的事情。不能以“一次函数调用只能匹配一个原子动作”作为传统方法的
普遍限制。单纯 batching 也不够强：直接构造 `Next*` 路径往往已经很自然。

更有说服力的问题是：**面对同一个优化实现，log 能否让开发者少设计几套辅助机制，
并把原本全局、定制的推理变成局部义务和可复用规则？**

| 潜在收益 | 当前依据 | 尚需验证的部分 |
|---|---|---|
| 输出依赖过去的合法动作，无需当前状态继续保持当时的条件 | raft-rs 的历史 read witness 与输出保持引理 | 与直接维护 pending output／certificate 的方案做同条件比较 |
| 发送、读取、持久化、恢复共用一套历史依据 | raft-rs 的输出见证、`durable / pending` 前缀证书链 | 统一接口究竟减少多少辅助结构及它们之间的一致性证明 |
| 函数边界和规范动作边界不同，仍按固定流程组织证明 | Raft 的开放片段、跨 helper 关闭；TCP 的一次处理对应多个动作 | 将各案例中的做法抽成共同接口，验证新实例能直接复用 |
| 给优化提供可组合的证明规则 | append 分解、deposit 的分组／交换示例、TiKV 的 framing 引理 | 真正多个未完成操作交错、异步完成与 crash 的统一 soundness |
| 开发者有清晰的任务清单，失败更容易定位 | 当前 coupling、Close 和 composition 已有明确职责 | 检查失败是否能稳定定位到记录、表示、动作或环境，而非仅换一个复杂 invariant |
| 减少后续优化引起的证明改动 | 共用规范与局部证书提供了可能性 | 用同一实现的优化前后版本测量修改传播范围与验证稳定性 |
| 集中审查决定语义的接口 | 可以从最终定理整理 spec、观察对应、外部契约和范围条件 | 自动生成准确的依赖清单，证明并未把困难藏进调用前提 |

最值得进一步探索的实现，是同时存在多个 pending 操作，且状态更新、持久化完成、
回复输出发生在不同时间的实现，例如 OpenRaft 与 TiKV 的相关路径。它们可能需要维护
“发生过什么、哪些效果已生效、现在能据此输出什么”之间的关系。
**这些是强候选，不能写成当前框架已经解决任意异步交错。**

### 2.2 传统证明是否最终也需要类似 log 的东西

比较合理的判断是：涉及历史输出依据和异步完成时，直接证明常常也需要历史信息、
证书、pending 集合、版本或依赖关系。统一 log 可能避免这些机制各自独立、又互相证明一致。

但不能据此声称传统方法“不得不重建完整 log”。信息可以被压缩成 token、集合或版本号，
也可能由已有证明库承担。某些 group commit 路径在 flush 时完成抽象提交，随后维护
pending sends，就能得到简洁的直接证明；效果还取决于网络允许怎样丢失、重复消息。

应比较满足同一任务所需的证明结构，而非要求 baseline 禁用 ghost state，或要求它
采用一个明显不适合该实现的状态映射。

## 3. 各案例提供了什么重构依据

以下来自本轮源码与文档调查。不同分支的完成度与覆盖范围不同，不能把表中机制理解为
同一套框架已经覆盖的功能；本次记录也没有重新运行全部案例的验证。

| 案例 | 已有结构与可复用部分 | 仍需保留的定制工作／边界 |
|---|---|---|
| raft-rs | 字段效果 replay、开放／关闭片段、batch 分解、历史输出见证、持久化前缀链 | role-dependent view、消息 bundle、截断与配置变更，以及 host 的发送／持久化契约 |
| Mako | 已复用 Raft ghost log 与组合层；open/set/send/close 包装仍有重复 | core 状态映射、锁与 host 输入条件；复用协议不等于消除实现耦合 |
| OpenRaft | `segment_ok` 按完整片段构造见证；前缀与 frame 证明可提炼 | 压缩 LogIdList、shadow log、accepted/durable/committed 对应、read 的时钟与 quorum 依据；其 RaftOR 规范不能直接等同于 Raft 规范 |
| Kademlia | 完整 node log 已有携带值的 typed field、Open/Set/Send/Close、查询与 RPC 来源依据 | TTL、routing、query 状态和延迟 table maintenance；整张 map 的 Set 不适合直接支持独立 key 的交换 |
| TiKV 2PC | Stage/Submit/Applied/Discarded 生命周期、读与回复证据、实际存储修改的 replay、disjoint edit framing | MVCC 表示、snapshot/latch/Raft apply 契约；当前证书链仍要求串行衔接，不能把它当作任意并发 host 的证明 |
| Timely | `local_run` 的状态／action 序列、局部扩展、FIFO 组合、`TimestampLaws` | frontier／multiset 代数、operator capability 与嵌套 scope 条件；局部 `local_step` 尚不包含全部 PerformOp 合法性条件，组合层仍有残余义务 |
| smoltcp | handler 内关闭的 `Rec{step,now,recv,sent,post}`，一次处理按规范顺序记录多个动作 | concrete state 与 endpoint 的 `rel`、序号回绕、收发缓冲和 assembler；N3/N4 已推进到完成记录，仍须保留 N4 S1–S3、API 与 `ng_*` 等范围条件 |
| Materialize 探索分支 | 已有参数化的 `Segment<S,A>`、`valid_history`、`close` 和历史 refinement 引理 | CAS 丢失响应前后的 reference 环境模型不等于已验证实际 Postgres backend；成熟度不能与完整 port 混为一谈 |

Kademlia 应以 `src/protocol/Kademlia/ghost_log.rs` 和 `src/ports/kad/` 的完整 node 为依据，
不要用早期 `src/ports/libp2p_kad/ghost_log.rs` 的 query-only 原型代表当前案例。

这些案例最重要的共同点是**合法历史和可组合证书**，不是统一的原始日志格式。
Raft 的字段效果、TiKV 的 staged storage edits、TCP 的关闭记录都有各自的用处。

## 4. 建议的重构方向

### R1. 抽取小型、协议无关的证书核心

通用核心处理合法历史、append、拼接、前缀保持和历史证据保持。
允许至少两种 builder：逐效果记录并关闭片段；直接提供已证明合法的状态／action 记录。
二者都产生共同的证书接口，无需强迫 TCP 或 Timely 改写成逐字段 Set。

Materialize 的 generic history 是可行性起点。前轮调查将其中纯 generic core 原样单独抽出，
用 Verus `0.2026.10.04.fc7d32e` 和 `--no-cheating` 验证得到 2 verified、0 errors。
这只验证该小核心；完整模块的试跑遇到可变引用 postcondition 语法兼容问题，未据此声称
整个分支通过，也未证明该接口已经足够容纳其他案例。

验收标准是至少两个不同协议复用同一核心，保留原有 concrete-to-spec 结论。
优先用桥接引理接入现有证书，避免一次性重写所有协议证明。

### R2. 从 schema 生成有类型的 effect 与记录操作

Raft 目前将 `LogField` 和 `LogValue` 分开；`apply_set` 对不匹配组合有默认不更新分支。
可改为类似 Kademlia 的 `Effect::Term(value)`、`Effect::Store(value)`，从类型上消除无意义组合，
再生成 replay、record 和局部保持引理。

schema 可以声明字段、更新粒度和不变量依赖。将来若要交换不同 key 的操作，应记录 per-key
更新或有语义的 delta，而非只能记录整张 map 的新值。

有类型并不自动保证“没有漏记和乱记”。记录操作仍需连接实际读写；涉及具体输出的覆盖
也必须在最终结论中体现。生成器产物应由 Verus 检查，不能默认信任生成出的对应关系。

### R3. 模板化 frame 与不变量保持证明

现有 `inv_mid`、`inv_but_wire`、`inv_sans_promotable` 等变体，以及 OpenRaft 中长串
“这些字段没变”的证明，有明显的机械部分。可由字段依赖声明生成哪些 invariant 保持、
哪些需要重新证明，并提供标准的 open/record/close 包装。

真正的语义关系仍需证明，例如 log 截断后 commit 的约束，或压缩表示为什么对应完整日志。
不能仅把这些条件搬进一个更大的 `log_wf`，就声称减少了工作。

### R4. 提供 batch 与有限抽象路径模板

开发者提供初始对应、每个元素的动作合法性和必要的 loop invariant；框架负责有限路径归纳、
拼接与最终证书。候选实例包括 raft-rs append、Kademlia bucket maintenance、TiKV 多 key
处理和 Timely 批量输入。

中间抽象状态如何构造，以及 batch 的输出、错误与原子性是否匹配，仍是实例义务。
这个模板不依赖交换规则，也不意味着任何 batch 都可以分解。

### R5. 统一稳定证据与效果生命周期

输出可以引用某个已关闭动作或合法前缀；框架证明后续扩展不会使已有证据失效。
把 read witness、wire output、pending certificate、durable certificate 的共同保持机制提取出来。

接口必须清楚区分：

- 规范允许产生某个输出，与实现确实产生了该输出。
- 已提交存储请求，与存储效果已生效、已持久化。
- 明确没有生效，与超时后结果未知。
- 抽象读动作已合法完成，与 host 已应用足够的状态可以返回结果。

例如 TiKV 的未知结果不能直接归为 Discarded；CommitAck 本身也不能替代实际存储状态依据。
Raft 的部分抽象 Send 用于见证分解，不是物理发送轨迹。需要独立的实际 I/O 对应规则。

### R6. 分层抽取组合证明与环境模型

共同提取 schedule、计数／投影与归纳骨架；分别实例化允许丢失／重复的网络、FIFO 通道、
存储与恢复，以及必要的时钟契约。节点历史组合起来，应保证存在满足所选因果与观察约束的
全局规范行为，进而使用规范的安全定理。

不能将不同环境都压进一个语义不清的万能网络。Timely 的 operator／scope 条件、TiKV 的
snapshot／apply 条件应显式出现在证书的待履行环境义务中，避免局部证书看似已经证明一切。

### R7. 将交换规则作为独立的后续模块

先从 TiKV 的 `same_key`、`disjoint_edits` 和读稳定性引理提炼 footprint 规则。
至少区分互不干扰的状态修改、具有历史依据的延迟输出、需要领域语义证明的 commutation。

规则必须证明实际访问被 footprint 覆盖、交换后 guard 仍成立、状态及目标观察对应、必要的
因果顺序不变。框架再证明多次合法交换的闭包，而非要求开发者手写每条重排序列。

这部分需要新的 soundness 工作：多个开放操作、每个执行前缀、crash 和跨节点因果关系，
不能由“最终 replay 相等”推出。现有 deposit 示例是起点；当前主要生产案例的串行片段
证明不能自动升级为任意交错证明。

### R8. 区分通用框架与领域引理库

quorum、序号算术、signed multiset、MVCC 等可各自建库。Raft 多实现共享协议证明的收益，
与不同协议共享证书框架的收益应分别报告。领域引理可复用，不代表语义工作已被 log 消除。

实现上优先“小 generic core + 生成的具体类型包装”。避免一开始引入覆盖全部协议的大型
trait 层，造成额外的量词、trigger 和求解器不稳定问题。

### R9. 从最终定理生成义务与信任清单

清单应沿最终结论的依赖区分：已机器检查的义务、trusted 接口、尚由 caller 保证的条件、
配置和 API 范围排除项。单纯统计 `assume` 或 proof LOC 不足以说明人工审查成本。

尤其不能新增 `requires model::Next(...)`，或把会触发缺陷的行为排除到 gate 外，随后宣称
框架完成了这部分证明。模板必须让这些条件更显眼、更容易履行和核查。

## 5. 开发者的固定流程，以及仍需定制的三个接口

期望的工作流：选择规范与环境模型 → 定义表示关系与 effect schema → 在实现中记录 →
实例化动作／batch 模板 → 连接输出和持久化证据 → 实例化组合定理 → 检查义务清单。
交换模块只在实现确实需要时启用。

定制证明主要收敛到三个接口：

| 接口 | 开发者必须解释清楚的事实 |
|---|---|
| 表示关系 | 具体状态连同必要辅助状态，怎样对应抽象状态；允许 relation、历史依赖和 lazy representation，不能强制都写成纯 `alpha(concrete) == replay(log)` |
| 动作合法性 | 实际 guard、读取、修改和输出为什么构成独立规范允许的动作或有限路径；Close 是交付证明的位置 |
| 环境桥接 | 真实 I/O、时间、存储完成、恢复和 callback 如何满足局部证书与组合模型要求 |

人工审查应集中在这些接口、规范是否表达目标性质，以及最终定理是否覆盖实际输出和所声称的
执行范围。仅证明 `ep == replay(log)` 不够，例如 TCP 还需要具体 socket 与 endpoint 的 `rel`。

另一方面，已由验证器检查的辅助证明和交换引理无需逐个重新人工证明；自定义 invariant
也不因其“自定义”就天然属于 trusted base。关键是最终 theorem statement、外部假设和覆盖
是否正确。更小、更规则的接口可以帮助审查，但目前不能承诺只看几条 `log_wf` 就足够。

## 6. 建议的探索顺序与对照实验

以下是后续工作的候选顺序，不代表已经安排实施。

1. **顺序核心。** 用 Kademlia 和 TCP 检验 effect builder 与 closed-record builder 能否共享
   小型证书核心；以桥接定理保持既有结论。
2. **复用密集部分。** 在 raft-rs、Mako、OpenRaft 中抽取 frame、batch 与稳定输出／持久化证据。
3. **用不同语义检验接口。** 接入 Timely 和 TiKV，检查残余环境义务、关系式表示和 staged/applied
   区分是否真正被接口容纳。
4. **受限交换与异步。** 选择真实交错路径，建立观察、前缀与 crash 的规则和正反实例，再扩展范围。

优先考虑三个实验：

- **raft-rs 的 log 消融。** 在同样的代码、规范和 host 边界下，以抽象状态加定制证书替代统一 log，
  比较 read、wire、durability 三部分需要的辅助状态、一致性证明和改动传播。
- **TiKV 独立 key 的交错。** 尝试让 A 获取 snapshot 后，B apply，再 A apply；利用已有 framing
  证明替代串行 `linked` 条件，明确 snapshot、锁和回复的前提。此项尚未完成。
- **同一交换规则的正反实例。** 既接受正确的独立更新，也拒绝 stale snapshot 或 guard-before-lock
  一类错误；可用 KAD04、Mako B17 相关路径作为候选，先核对它们的观察与环境是否适合比较。

baseline 应允许辅助状态、`Next*` 和既有库。两边必须保持相同的实现行为、规范、观察和环境
假设。记录手写／生成／库证明的分工、不同辅助结构的数量、优化后的修改范围、验证时间及
稳定性、剩余假设与覆盖范围。框架初次开发成本与后续复用成本分开计算。

判断“减少困难”的标准是开发者少承担了哪些义务或推理，而不是代码被移动到了另一个文件。

## 7. Paper 可以怎样表述

当前适合强调：已有案例展示了历史见证、动作分段、batch 分解、输出证据与分布式组合的作用；
这些结构具备抽成固定证明接口的基础。避免声称一般 refinement 理论上无法完成这些任务。

如果上述重构与评估成功，更强的贡献表述可以是：

> Ghost log 为优化实现提供一套统一的 refinement 证明接口。开发者局部证明效果的记录和
> action 的合法性，框架复用历史证据、执行重组和分布式组合的证明，减少针对实现结构定制的
> 辅助状态与全局推理，并明确列出仍需审查的语义接口和环境条件。

其中“执行重组”的覆盖范围必须对应实际证明；当前不能暗示任意异步交错、crash 或
prophecy 都已经统一支持。最强的 story 是展示一个真实优化：直接证明需要若干互相关联的
辅助机制，使用规则后只需少量局部义务，而且更换实现策略仍能复用其余证明。

## 8. 证据入口与版本

主要源码入口如下；Timely 链接固定到调查版本，其余使用本分支的相对路径：

- [Raft log 定义与 refinement](../../../src/protocol/Raft/ghost_log.rs)、
  [组合证明](../../../src/protocol/Raft/ghost_log_compose.rs)。
- [raft-rs coupling](../../../src/ports/raftrs/coupling.rs)、
  [输出见证](../../../src/ports/raftrs/outputs.rs)、
  [持久化证书链](../../../src/ports/raftrs/certs.rs)、
  [组合桥接](../../../src/ports/raftrs/compose_bridge.rs)。
- [Timely 局部历史](https://github.com/ZhangZihao270/ghost-log-refinement/blob/aec7996d564ee419903ae0edc7e5fd678836da5c/src/ports/timely/refine.rs)、
  [环境与组合条件](https://github.com/ZhangZihao270/ghost-log-refinement/blob/aec7996d564ee419903ae0edc7e5fd678836da5c/src/ports/timely/compose.rs)、
  [表示与 TimestampLaws](https://github.com/ZhangZihao270/ghost-log-refinement/blob/aec7996d564ee419903ae0edc7e5fd678836da5c/src/ports/timely/alpha.rs)。
- [deposit_batch](../../../src/examples/deposit_batch/log.rs)、
  [deposit_settle](../../../src/examples/deposit_settle/log.rs)。

跨分支依据使用下表的 commit 与仓库内路径定位，可通过 `git show <commit>:<path>` 阅读，
无需切换当前工作分支。它们是本轮调查的版本入口，不保证对应分支此后保持不变。

| 案例／分支 | 调查版本 | 主要路径 |
|---|---|---|
| 调查时的 `timely-1` | `aec7996d` | 上述 Raft、raft-rs、Timely 与示例路径 |
| `raft-rs` | `c9071e84` | `src/ports/raftrs/{coupling,outputs,certs}.rs` |
| `work/mako-raft-log-refinement` | `80dffcc3` | `src/ports/mako/core/src/coupling.rs` |
| `openraft` | `dc0c59a3` | `src/ports/openraft/coupling/{segment,gstate,view,sends}.rs` |
| `libp2p-kad-fixes` | `d9d6f91c` | `src/protocol/Kademlia/{ghost_log,compose}.rs`、`src/ports/kad/{behaviour,table_log}.rs` |
| `work/tikv-2pc` | `1834fcb7` | `src/ports/tikv/{ghost_log,certificate,framing,representation,certified,storage}.rs` |
| `smoltcp` | `85979fb9` | `src/protocol/Tcp/{ghost_log,compose}.rs`、`src/ports/smoltcp/socket/tcp.rs`、`docs/ghost-log/smoltcp/{roadmap,coupling}.md` |
| `origin/work/materialize-persist-log-refinement` | `6510537a` | `src/ports/materialize_persist/{apply,schema_machine,retry,frontier}.rs` |

这些是项目内部可行性依据，不构成与已有研究相比的新颖性证明。正式 paper 仍需逐项核对
history、reduction、block refinement 和已有模板化验证框架，避免把共同技术包装成独占能力。
