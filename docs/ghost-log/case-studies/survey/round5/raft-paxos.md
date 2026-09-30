# Round 5：年轻 Rust Raft / Paxos 候选

调研日期：2026-09-30。范围：作者自研的 crash-fault consensus；检查 GitHub 主仓库、Cargo 依赖、实际源代码、发布下载数据、近期修复和测试。本报告不把发现 `unwrap` 当成发现 bug，不把下载等同独立生产采用，也不把已经有模拟测试作为排除条件。

## 结论

**优先试 noraft；OmniPaxos 是采用证据更强、协议更不同的第二候选；raft-io 只保留观察。没有找到三个同样扎实、无条件满足全部需求的候选。**

| 候选 | 单线程核心及规模 | 年轻/缺陷信号 | 使用证据 | 判断 |
|---|---|---|---|---|
| noraft | 8 文件，1,691 code LOC；0 async、unsafe、atomics、共享内存；零运行依赖 | 0.7.1；2026 年 7–8 月投票、快照、持久化顺序、多数集合密集修复 | 4,427 总下载、2,987 近期下载；两个依赖均同作者 | 技术最佳；使用面弱，按用户允许下载量的宽松标准有条件入选 |
| OmniPaxos | 核心 crate 全特性源码 3,700 code LOC；默认不编译 logging/unicache；顺序核心无 async | 0.2.3；2026-09 新增 runtime；多种恢复、快照、reconfig、batching | 31,191 总下载、5,831 近期；独立 tsoracle 直接依赖；论文作者继续维护 | 推荐，但只能先选同步 replicated-log 核心；不能称整个 async API 已覆盖 |
| raft-io | 2,260 code LOC 包括可选 WAL/framing；纯 step/event/action | 2026-05 新建，6 月快速加入复杂功能；尽管版本 1.0，运行经历短 | 191 总下载、35 近期；0 crates 反向依赖；Hive DB 仅作者声明 | 不足以认定“非玩具有用户”；观察，不作为主推荐 |

所有下载来自当日 crates.io API（recent_downloads 是服务统计窗口，不是独立用户）。版本号本身不能用于推断缺陷率。候选的当前代码均未在本轮发现新的可达安全 bug。

## 计数与固定版本

使用 cloc 1.98 code LOC，排除注释、空行和尾部 `#[cfg(test)] mod tests`；保留生成宏调用和全部生产辅助模块。noraft lib.rs 中间的 `#[cfg(test)] extern crate std` 单独删除，**没有在首次 cfg(test) 处截断整个文件**。对所选核心，代码形态检查覆盖全部 `.rs`；全系统依赖不声称都无 unsafe。

逐文件结果及本轮所有克隆的完整 commit 保存在 [raft-paxos-evidence.json](raft-paxos-evidence.json)。计数脚本 [raft-paxos-count.py](raft-paxos-count.py) 指明 clone 目录布局与裁剪规则。统计是候选范围，不是最终形式化证明闭包。

| 仓库 | commit | 最近 commit |
|---|---|---|
| sile/noraft | `f21ec1664b4397899d917714a730570bf5dc4f1f` | 2026-08-22 |
| haraldng/omnipaxos | `e48d757fea99fdc21879680eea850deee358e1a4` | 2026-09-25 |
| jamesgober/raft-io | `0e5072dee8400772b01898c524946a5bff7a1e43` | 2026-06-17 |

## 1. noraft：首选小规模 bug-oriented pilot

[仓库](https://github.com/sile/noraft)、[固定源码](https://github.com/sile/noraft/tree/f21ec1664b4397899d917714a730570bf5dc4f1f/src)、[Cargo](https://github.com/sile/noraft/blob/f21ec1664b4397899d917714a730570bf5dc4f1f/Cargo.toml)。作者将 crate 描述为 no_std、sans-I/O、无依赖的 Raft 实现。Cargo 没有 raft-rs/openraft/etcd 依赖；实际选举、复制、配置变更源码在本库，未发现其为 etcd 移植版的声明或证据。

### 代码与功能边界

`Node::{handle_message,handle_election_timeout,propose_command,propose_config,handle_snapshot_installed}` 均通过 `&mut self` 修改本地状态；`Actions` 返回保存 term/vote、追加日志、发送消息、安装快照等动作。核心没有 async，也不依赖 async runtime；**核心协议逻辑落在 async 中的数量为零**。不是通过删掉选举、快照或成员变更才获得干净边界。

逐文件 code LOC：node 807、log 381、message 159、action 94、config 93、quorum 77、lib 63、role 17。功能包含集群创建、joint consensus、非投票成员、选举、复制、快照、恢复、提交状态查询。

**重要缺口：`LogEntry::Command` 不携带真实 command payload。** 主机另存命令字节，核心主要管理日志位置、term 与配置。可以证明 election safety、log matching、leader completeness、提交位置保持等；要上升到“客户提交值不冲突/已确认业务操作不丢失”，必须显式证明或信任 host 中 payload 与 `(term,index)` 的对应关系、快照内容和持久化顺序。不能把日志元数据证明包装成完整 KV 服务线性一致证明。

### 为什么值得查 bug

近期修复不是纯重构，包含实质协议错误：

- [PR #22](https://github.com/sile/noraft/pull/22)：RequestVote 的日志新旧只比较 index，没有按 Raft §5.4.1 比较 `(last_term,last_index)`；补丁及 `high_term_candidate_with_stale_log_is_rejected` 回归能作为具体起点。
- [PR #27](https://github.com/sile/noraft/pull/27)：`Actions::next()` 原顺序可能在日志落盘前广播已提交内容，修复单 voter + non-voter 的持久化顺序。这里 ghost trace 与真实外部动作排序尤其相关。
- [PR #24](https://github.com/sile/noraft/pull/24)：同 term 的 AppendEntries 处理。
- [PR #28](https://github.com/sile/noraft/pull/28)、[#29](https://github.com/sile/noraft/pull/29)：快照后待处理日志后缀、待发送回复 term 的维护。
- [PR #37](https://github.com/sile/noraft/pull/37)：移除不可靠的 NodeGeneration/log-loss recovery 机制，明确稳定存储不回退的合同。说明恢复语义仍在收敛，但不能把多数副本丢稳定存储这种超出 Raft 假设的情况宣称为当前 bug。

### 测试成熟度与实际运行

不能宣传“测试很少/无模拟”：除内嵌单测之外，tests + pbt 有 **4,197 Rust code LOC**；PBT 包括 log、message、node、config、cluster safety、recovery、membership、liveness。cluster safety 明确用 20–200 步随机序列检查五个 Raft safety 性质，并模拟丢包、重复、崩溃、快照、持久化窗口。7–8 月刚增加这一轮强化，属于年轻系统开始系统化测试，并不代表已全面验证。

本轮在固定 HEAD 实际执行：

```sh
cargo test -p noraft --test test_scenario
```

**22 passed，0 failed**，其中包含 #22、#27 的回归。没有回退到漏洞版本执行对照，也没有运行长时间 PBT；不能称已完整复现旧版本缺陷。

### 使用证据和限制

[crates.io](https://crates.io/crates/noraft) 4,427 总下载/2,987 近期，GitHub 54 stars。两项反向依赖分别是同作者 [rufton](https://github.com/sile/rufton)（README 仍 WIP，仅 25 下载）和 [sukari](https://github.com/sile/sukari)（实际持久化存储库，仅 39 下载）。因此：**有发布和小规模生态活动，没有证据支持独立生产用户**。如果“不是玩具”要求真实部署而非下载，这一关尚不满足。

### 明确证明目标

1. 合法集群执行中同一 term 至多一个 leader；已提交位置的值/term 不被后续合法 leader 覆盖。
2. 配置变更、快照、恢复保持上面的 safety。
3. 遵守 documented API 前置条件、稳定存储/网络合同的所有执行不 panic；有限整数溢出需单独处理，不能默认数学整数。

源码中的 `unreachable!`、`Quorum` 零 voter panic、`Term::next` 的有限整数运算都是义务入口，**没有证明其在合法执行可达，故不是本轮发现的 bug**。建议先验证 #22 的跨选举路径，以及 #27 的持久化/可见输出路径；再做快照与 joint consensus 组合。

## 2. OmniPaxos：更强的独立采用与协议差异

[仓库](https://github.com/haraldng/omnipaxos)、[Cargo](https://github.com/haraldng/omnipaxos/blob/e48d757fea99fdc21879680eea850deee358e1a4/omnipaxos/Cargo.toml)、[EuroSys 2023 论文入口](https://omnipaxos.com/)。Sequence Paxos + Ballot Leader Election 为作者实现，不包装 raft-rs/openraft。论文是独立协议来源，但本轮未审计其机器化模型，不声称现有 TLA spec 可直接使用。

### 核心与 async 边界

`OmniPaxos<T,B>::handle_incoming/tick/append/reconfigure/trim/snapshot` 是同步 `&mut self`；Sequence Paxos leader/follower、存储 cache、BLE 同样同步。全核心源码 3,700 code LOC（包含不默认启用的 unicache 594 行、logging helper 20 行）；默认不启用 logging，所以唯一 `Mutex` 位于排除的 slog logger 内，不属于协议状态。没有发现核心 unsafe、Atomic 或共享协议内存。

**不能把 2026-09 新加的 async runtime 全称作 I/O。** [PR #170](https://github.com/haraldng/omnipaxos/pull/170) 新增 `append_notify`，有 `TaggedProposal/Assigned`、批量索引分配、ballot/超时/superseded 判定。runtime 共 **883 code LOC**，其中 actor.rs **538 行**，混合调度和这些附加协议语义；actor 的 `handle_command`、`detect_and_emit_events`、`run` 是 async。同步日志共识核中 async 逻辑为 0，但若目标包含 async API 的客户确认正确性，必须把这部分纳入，不能把它作为无语义的 host。本轮没有精确分摊 538 行中每一行是否协议逻辑，故以文件总量给出保守边界。

### 使用和成熟度

[tsoracle](https://github.com/prisma-risk/tsoracle) 是独立组织的真实代码依赖，workspace Cargo 指定 `omnipaxos = "0.2"`，提供 timestamp oracle 的 Paxos driver、集群示例与测试；这比纯作者 demo 强，但仓库自称 production-ready 不等于已证实生产部署。六项 crates 反向依赖中三项来自 tsoracle、三项为 OmniPaxos 自身生态。31,191/5,831 下载支持小规模使用，远不能与 TiKV 相提并论。

作者 README 明确 in-development；本轮 HEAD 刚恢复大量维护、新增 actor runtime；但 core 并不是刚写出来。tests 目录已有 **3,418 Rust code LOC**，覆盖 batch、quorum、reconfig、recovery、atomic storage、snapshot 等。不能称稀少测试；测试工具还有不能在同一 storage batch 内插入 tick 的明确限制（tests/utils.rs），值得审查故障模型。

### Bug 与 panic 目标

- [issue #156](https://github.com/haraldng/omnipaxos/issues/156)：leader 向不存在的 peer 发 Prepare；已有修复，非直接证明 conflicting decision。
- [PR #154](https://github.com/haraldng/omnipaxos/pull/154)：`try_become_leader` overtaking logic。
- [issue #145](https://github.com/haraldng/omnipaxos/issues/145)、[PR #146](https://github.com/haraldng/omnipaxos/pull/146)：ConfigError::source 自引用导致格式化递归崩溃；是实际 panic/栈溢出故事，但不属于共识安全。
- [issue #136](https://github.com/haraldng/omnipaxos/issues/136)：丢失 ForwardProposals 无恢复，主要是活性，不能当作已确认数据丢失。

核心对 storage error 有显式 `expect(WRITE_ERROR_MSG)`/`expect(READ_ERROR_MSG)`。**如果“不 panic”包含合法磁盘 I/O 错误，原版就不满足这一目标**，必须修改错误传播或明确 fail-stop 模型；不能偷偷假设存储永不返回 Err。协议状态安全与错误时 panic freedom 是两件事。

推荐目标：decided 日志前缀不可冲突、snapshot/trim 后仍保持已决定前缀、reconfiguration 的相邻配置安全；用户通知语义先不要纳入。优先检查缓存/原子存储批次、快照和恢复的组合。比 noraft 更适合展示不同于 Raft 的协议价值，但不应承诺更容易出新 bug。

## 3. raft-io：技术通过，采用待证

[仓库](https://github.com/jamesgober/raft-io)、[固定 Cargo](https://github.com/jamesgober/raft-io/blob/0e5072dee8400772b01898c524946a5bff7a1e43/Cargo.toml)。无现成共识依赖，`RaftNode::step` 输入事件返回动作；源码 forbid unsafe，未发现 async、Atomic、Mutex/RwLock/Arc。2,260 code LOC 包含可选 WAL adapter/framing；8K 限制宽裕。

5 月 29 日建库、6 月两轮里程碑快速加入 membership、learner、snapshot、recovery、ReadIndex，虽然版本已经 1.0，仍有短运行经历风险。已有 proptest、adversarial deterministic harness、decode fuzzing；README 的 “jepsen-style” 是作者自己的 harness，**不是已通过正式 Jepsen 审计**。

[CHANGELOG](https://github.com/jamesgober/raft-io/blob/0e5072dee8400772b01898c524946a5bff7a1e43/CHANGELOG.md) 提到恢复分区的 pre-vote 活性修复、WAL 解码长度检查避免巨量分配。没有公开 issues 记录；不将 changelog 自动升级为生产事故。

191/35 下载、GitHub 1 star、零 crates 反向依赖不足以建立独立使用。README 声称供 Hive DB 使用，尚未核实直接依赖；且其 “consumed by wal-db/pack-io” 表述与本库 Cargo **依赖这两者** 的方向不一致，不采信为下游证据。建议观察，不因“看起来容易找到错”就替代使用证据。

## 其他筛除/降级

| 候选 | 检查结论 |
|---|---|
| toydb | 自研同步 Raft core 约 1,133 code LOC，无 unsafe/atomics；但 README 明确教学项目，7K stars 是关注不是生产用户；已有大量 goldenscript，未找到独立真实采用。不作为本轮非玩具主案例。 |
| spacewalkhq/raft-rs | 自研但 server.rs 的 follower/candidate/leader、vote/append处理均 async，并持有 `Arc<Mutex<StateMachine>>`；核心协议不能解释成 async 仅 host。排除。 |
| ruraft | 2024 后未维护，README WIP/untested 与宣传相冲突；复杂 async 框架，HashiCorp lineage；不满足此次干净顺序核心和采用要求。 |
| ditsing/ruaft | 2024 后未维护，线程池/RPC 并发架构，不是所需纯顺序核；没有足够新采用证据。 |
| raftlog | frugalos 确有下游，但 HEAD 2021、源码公开 `unsafe fn io_mut`，不符合当前硬条件与年轻方向。 |
| paxakos | HEAD 2023-01，最近下载仅 152，缺乏当前维护/采用证据；未深入证明闭包。 |
| rafter | 2026-07 新建，1 star，已有大量 TLA/模拟文件；未找到独立采用证据。因采用不足降级，不是因为它有模型检查。 |
| Crabka KRaft | 作者明说 greenfield/no production users；独立 Kafka 元数据协议规范很清楚，但 controller.rs 含 substantial async 协议处理，不能从纯 core 宣传推断完整核心通过；当前不主推。 |

## 下一步与可信结论

若按“有下载即可”的标准，**noraft 是这一领域最合适的短周期试做对象**。如果坚持独立下游，**OmniPaxos 的证据更强**。两者都应先明确 panic 故障域、持久化输出合同和实际功能闭包，再开始证明；不要以找到一个边界 panic 替代分布式 safety 故事。

本轮完成：固定源码检查、Cargo 排除包装、模块计数、当前官方 API 元数据、公开 bug 证据审查，以及 noraft 22 项现有回归实际运行。未完成：新 bug 搜索/最小化、旧版本对照复现、完整依赖无 unsafe 审计、生产部署核验、形式化证明。
