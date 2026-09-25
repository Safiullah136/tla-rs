# raft-rs 移植审计（diff-1 分类账 + diff-2 纯加行账）

> 阶段 2 A1 起建，2026-09-07。对象：tikv/raft-rs @
> `ad13f3d90780f53aea2488c6a4b76c0d334bf136`（v0.7.0-29-gad13f3d，2026-05-13），
> 钉在 `third_party/raft-rs.lock`；`scripts/fetch_raftrs.sh` 取回参考副本，
> `scripts/port_diff.sh` 逐模块量化本账本的每一条。
> 章节：§1 纪律 · §2 允许变换（含移植前探针的实测量） · §3 裁剪与配置门 · §4 diff-1 逐条账 ·
> §5 A2 契约 · §6 A5 契约账 · §7 diff-2 规则 · §8 差分测试 · §9 性能。代码文件头引用的 "§4" 是 §4。

本文档是"移植版 = 原版"这一主张的静态证据链。两笔 diff 分开记账：

- **diff-1（移植差）**：原码 → 可编译版。零 ghost。每处变换归入 §2 允许清单的
  某一类，逐条记入 §4。
- **diff-2（插桩差）**：可编译版 → 插桩版。**纯加行**：每一行都是 ghost/proof 行，
  lint 可查（§5）。

---

## 1. 移植纪律

1. **移植 ≠ 重写**。结构、分解、调用图、语句顺序原样保留。函数不合并、不拆分、
   不重排；控制流不改写。
2. **只在 Verus 子集拒收处做变换**，且变换必须属于 §2 清单。清单外的需求 = 先扩
   清单（记理由），再动代码。
3. **每类变换须满足"性能等价或可论证优于"**（探针 §4 决定 2 附带条款）。
4. **模块布局与公开类型形状贴着 raft-rs 排**：文件一一对应（`src/ports/raftrs/`
   镜像 `raft-rs/src/`），公开 API 同名同形，为 tikv drop-in 保兼容（roadmap §4）。
5. **gate 用配置或退化常量，不用改码**（§3）。被 gate 的路径若与保留路径缠绕，
   钉退化常量使其成为死分支，代码保留原样。
6. **payload 不透明**：entry data 存 `Vec<u8>` 透传，协议层不解释。
7. **许可与署名**：raft-rs 为 Apache-2.0（etcd 血统）。每个移植文件保留原版
   版权头，`//!` 移植头放在其后；本仓库 LICENSE 侧的 NOTICE 在 A1 收尾时补。

## 2. 允许变换清单（diff-1 类别，含实测量）

| 类别 | 编号 | 变换 | 实测量 | 性能论证 |
|---|---|---|---|---|
| slog 日志 | T1 | 宏调用整块删除 | 87 次调用 / 501 行 | 零开销：日志本就在热路径外或被 level 门 |
| protobuf 访问器 | T2 | `get_x()` / `set_x()` / `mut_x()` → 字段访问；类型换 `eraftpb.rs` 自有结构 | 366 处 | 等价或优（去掉 accessor 间接层） |
| 组合子 | T3 | iterator 链 → 显式循环；闭包内联 | 148 链 / 103 闭包 | 等价（rustc 对两者生成同等代码） |
| 泛型单态化 | T4 | `T: Storage` → `PortStorage`；`Raft<T>`/`RaftCore<T>` 去类型参数，Deref 套娃拆为显式 `self.r.x`；实参位 impl-Trait → 具体类型 | 31 签名点 | 等价（单态化即 rustc 本来的产物） |
| unsafe 消除 | T5 | `MajorityConfig::committed_index` 的 MaybeUninit 栈数组 → 定长数组 + 长度 | 2 处（同一函数） | 等价（n ≤ 7 定长栈数组） |
| 排序 | T6 | `sort_unstable_by` → 带规约的插入排序 | 4 处 | 等价（n ≤ 7 时 std 内部本就退化为插入排序） |
| 集合类型 | T7 | `VecDeque` → `Vec`；`HashMap`/`HashSet` 保留（vstd 覆盖） | 3 处（raw_node ReadState 队列） | 队列长度常量级，等价 |
| 字符串/格式化 | T8 | `format!`/`String`/Display 外提到 external 模块 | 19 处（errors/Display） | 非热路径 |
| 其他 | T9 | `mem::take` 系、`Option` 组合子等零星子集问题的局部改写 | ~6 处 | 逐条记 |


**移植前探针（2026-09-06，`scripts/raftrs_compat_probe.py`，剔除 `#[cfg(test)]`）**：非测试代码 7,265 行，
不兼容构造以语句为粒度嵌在协议核心函数体内（`step()` 开头 40 行的 term 级联全部在子集内，中间嵌一个
15 行的 `info!` 宏），所以"整体标 external 以免移植"不可行，只能逐语句变换。实测量：组合子链 148、
slog 宏 87 次 / 501 行、protobuf 访问器 366、泛型 / trait 签名点 31、unwrap / 断言 259、闭包 103、排序 7、
unsafe 2（同一函数）、浮点 0；raft_log.rs 独占 116 处 unwrap 是 A2 主战场。探针逼出的三个决定：单态化
（后在 A2 改为保留泛型、只拆 DerefMut，见 §5）、排序式 quorum 走带规约的插入排序 + 桥引理
`sorted_desc(m) ∧ v == m[quorum-1] ⟹ |{i: input[i] ≥ v}| ≥ quorum`（决定 2）、entry data 按不透明
字节透传（决定 3）。

每条 §4 记录必须引用一个 T 编号。另设两个记账类：**T9-import**（import 路径
重锚定：端口住在更大的 crate 里，`crate::` 与外部 crate 名需改指
`crate::ports::raftrs::{,shims::}`，由 `scripts/port_seed.py` 机械执行并逐文件计数）
与 **T9-lib**（raft-rs `lib.rs` 的镜像 `mod.rs`）。

**A1 实测（2026-09-07）**：编译通过只用到了 T1、T2、T7、T8、T9。**T3（组合子）、
T4（单态化）、T5（unsafe）、T6（排序）在 A1 一行未动**——它们是 Verus 验证区的
子集限制，rustc 本身照单全收；按"每类变换单独可量"的原则推迟到 A2 第 0 步执行。
T1 的实际做法也比清单更保守：slog 宏不删除，而是由 shim 定义为展开成 `()` 的
空宏（`shims.rs`），87 处调用 / 501 行原样留在源码里（死代码），仅 util.rs 的
KV 格式化函数（29 行）真正删除。

## 3. 裁剪清单与配置门（首投范围：选主 + 复制 + 提交）

### 3.1 文件级处置

**裁决修订（A1 第 1 天，2026-09-07）**：confchange/* 与 read_only.rs **也移植**，
不做文件级删除。理由：raft.rs / raw_node.rs / tracker.rs 与它们缠绕（`read_only`
字段、`Changer`、`ConfChangeI`、joint quorum），文件级删除要在保留文件里做数十处
手术，直接损害"结构 100% 保真"的主张；而 gate 的语义本就是"不可达"而非"不存在"
（§3.2）。这两块在 A2 保持 external（不进验证区），A3 不插桩。

| raft-rs 文件 | 行数 | 处置 |
|---|---|---|
| `confchange/{changer,restore}.rs`, `confchange.rs` | 472 | 移植；成员变更路径按 §3.2 钉死；A2 保持 external |
| `read_only.rs` | 136 | 移植；ReadIndex 路径按 §3.2 钉死；A2 保持 external |
| `*/datadriven_test.rs` | 406 | 不移植（`cfg(test)` harness） |
| `lib.rs` | 599 | 由 `mod.rs` 镜像其非文档部分（宏、别名、模块树、re-export）；文档示例不搬 |
| （raft-proto crate）`eraftpb.proto` + helpers | — | `eraftpb.rs` 自有结构 + 访问器 + 精确 `compute_size`（T2） |

### 3.2 路径级 gate（文件保留，路径钉死）

| 路径 | 钉法 | 效果 |
|---|---|---|
| snapshot：`handle_snapshot`、`restore`、`prepare_send_snapshot`、`request_snapshot`、`on_persist_snap`、Unstable 的 snapshot 半边 | PortStorage 不压缩 ⟹ `first_index() ≡ 1`、`snapshot()` 恒 Unavailable；Progress 永不进 Snapshot 状态 | 分支存在但不可达（A2 证 Compacted/Unavailable 不可达） |
| 成员变更：`apply_conf_change`、ConfChange entry 类型、`JointConfig.outgoing` | 成员集固定 = 退化 conf（outgoing 恒空、learners 恒空） | joint quorum 退化为单 majority |
| ~~prevote：`become_pre_candidate`、`MsgRequestPreVote*`~~ | **A7-2 起在门内**（`pre_vote` 任意；B24–B26） | 差分测试 cfg 1 一直开着 pre_vote |
| ~~check_quorum / lease：`tick_heartbeat` 的 quorum 检查、`MsgCheckQuorum`~~ | **A7-4 起在门内**：退位闭 `LAbdicate`（新 spec 动作），lease 下忽略投票是回滚的组，对过期 leader 的应答见 A7-2 | 时钟语义本身不证（"活跃"的判定是 bookkeeping） |
| ReadIndex：`step` 中 `MsgReadIndex*`、`handle_ready_read_index` | 依赖 read_only.rs，随文件 gate 出场 | |
| ~~leader transfer：`handle_transfer_leader`、`MsgTransferLeader`、`MsgTimeoutNow`~~ | **A7-4 起在门内**：两种消息是零语义 wire 消息（E1），leader 侧 stutter + 一次 `LSendAppendEntries`，目标侧 `LTimeout`（`CAMPAIGN_TRANSFER`）；边界 B28 / B29 | 差分测试 cfg 3 随机发起 transfer |
| learner / priority：`Progress.is_learner`、~~`Config.priority`~~ | learners 恒空；**priority A7-2 起任意**（只让拒票更多，B1 覆盖；#511 见 B25） | |
| ~~group commit：`use_group_commit`、`committed_index` 的 group 分支~~ | **A7-3 起在门内**：group 分支的答案不高于多数派位置，同一见证成立（§6.3） | tikv 扩展被证安全；差分测试 cfg 2 开着 group commit |
| ~~批量 entries：`prepare_send_entries` 一次多条~~ | **A7-5 起在门内**（`max_size_per_msg` 任意）：BR1 捆包视图 + BR2 ghost 分解，`coupling.md` §2.2 | 差分测试 cfg 1 / 3 用 1024 字节 |
| ~~提议转发：`disable_proposal_forwarding`~~ | **A7-4 起在门内**：follower 转发是零语义 wire 消息（E1），leader 收到走原有 `LClientRequest` | 差分测试各配置一直开着转发（raft-rs 默认） |
| batch_append / ~~skip_bcast_commit~~ | 默认 false | batch_append 留门外（B30，§6.5 的分析）；**skip_bcast_commit 2026-09-24 起在门内**（§6.9） |

### 3.3 配置门总表（差分测试两侧同配置）

| 配置 | 值 | 理由 |
|---|---|---|
| `max_size_per_msg` | 任意（A7-5 起） | 一条 wire 消息 = k 个 spec 步（BR1 / BR2） |
| `pre_vote` | 任意（A7-2 起） | 2026-09-24 起 pre-vote 消息读作 `CommitInfo`（`LShareCommit` / `LLearnCommit`），同意回复不建模；边界 B24–B26 |
| `check_quorum` | 任意（A7-4 起） | 退位 = `LStepAside`（2026-09-25 前叫 `LAbdicate`）；lease 忽略投票 = 回滚 |
| `read_only_option` | Safe（路径不可达） | ReadIndex gate |
| `batch_append` | false | 一条 AE 一条响应 |
| `skip_bcast_commit` | 任意（2026-09-24 起） | 少发一轮广播 = 少走几步 spec（§6.9） |
| `priority` | 任意（A7-2 起） | 拒票守卫已放宽（B1）；term 0 的 #511 路径按 B25 挡在边界 |
| `disable_proposal_forwarding` | 任意（A7-4 起） | 转发是零语义消息 |
| `max_inflight_msgs` | 任意（运行时的 `adjust_max_inflight_msgs` / `maybe_free_inflight_buffers` 也在门内，2026-09-24） | 流控是 bookkeeping；next_index 是 ghost 影子，spec 不约束发送时的推进 |

（首版在 spec 对表文档里，2026-09-07 迁入此处。每开一项少一行：这张表是覆盖率的进度条。）

## 4. diff-1 分类账（每处变换一行）

`scripts/port_diff.sh` 的 added/removed 数由本表逐条解释（端口文件头 4 行
`//!` 不计）。**A1 收口（2026-09-07）**：20 个模块、原版 10,001 行 → removed 171、
added 183、逐字保留 **98%**；`verus --crate-type=dylib --compile src/lib.rs` 出
`liblib.so`，全 crate 门 1256 项 0 错误 0 trigger 注记不变（端口全部在 verus!
之外，Verus 默认视为 external，A1 无需任何标记）。

### 4.0 端口自有文件（无原文对应）

| 文件 | 类 | 内容 |
|---|---|---|
| `mod.rs` | T9-lib, T1, T7 | raft-rs `lib.rs` 镜像：模块树、`pub use`、`prelude`；`fatal!` 改为直接 `panic!`（原版先经 slog 打 crit 再 panic，消息保留）；`HashMap`/`HashSet` 别名由 fxhash 改 std `RandomState`（T7；键为 peer id，条目个位数） |
| `shims.rs` | T1, T9 | `slog`：`Logger` 单元类型 + 六个展开为 `()` 的空宏（`warn` 经 crate 根 `#[macro_export]` 别名绕开内建属性名冲突）；`rand`：`rng().random_range(a..b)` 为进程级 xorshift64*（选举超时抖动，区间内任意值合法）；`fail`：`fail_point!` 空宏；`raft_proto`：re-export eraftpb 及 helpers、`protocompat`、`prelude` |
| `eraftpb.rs` | T2 | proto 消息 → `pub` 字段 struct；载荷字段 `Bytes = Arc<Vec<u8>>`（原版默认构建为 `bytes::Bytes`，§7.2）；singular message 字段用 `Option<_>`（prost/rust-protobuf "present" 语义，getter 缺省返回静态默认值）；提供源码调用到的全部 `get_/set_/mut_/take_/has_` 访问器；`compute_size` 按 protobuf3 线格式精确计算（varint tag/len、缺省省略、字段 16 双字节 tag），保证 `limit_size` 分批与原版逐字节一致；`PbMessage`/`PbMessageExt`/`PbError`；ConfChange 编解码用定长小端布局（仅 gate 路径可达） |

**A3 入口（2026-09-08，信任基最小化，`coupling.md` §7）**：port 自有的
验证过的入口，原函数原样保留。`raft.rs`：`valid_incoming`（`ensures r ==> step_pre(m)`）、
`step_checked`、自由函数 `append_msg_ok`；`step_pre` 增三条网络边界条件（B4 成功响应
`index <= last_index`、B6 `entries.len() <= 1`、B10 `index > 0 ==> log_term > 0`）；`Raft::new`
的受信契约补记空存储起始状态。`raw_node.rs`：`config_in_gate`/`new_gated`、`gated_msg_type`/
`step_checked`、`persist_records_check`/`advance_checked`，`persist_contract` 拆为
`persist_records_ok` + `persist_storage_ok`。`storage.rs`：trait 增 `spec fn spec_hard_state`，
`initial_state` ensures 绑定它；`MemStorage::initial_state` 的 `clone()` 改逐字段（T3）。
`errors.rs`：新增 `StepInvalid`/`StepOutsideGate`/`ConfigOutsideGate`/`StoreNotEmpty`/
`PersistContractViolated`（T9，Display/PartialEq 同步）。

**A4 入口（2026-09-08，`coupling.md` §6 / `composition.md`）**：
`raw_node.rs` `new_gated` 增"本节点是 voter"检查（否则 `ConfigOutsideGate`），`c` 绑定为
`{servers: range(0, |voters|), my_id: rank(voters, id)}`；`raft.rs` `step_pre` / `valid_incoming`
增 B20（建模类型 ⟹ `from` 已配置）。port 自有新文件 `compose_bridge.rs`（`Raft::lemma_node_cert`，
从 `ports/mod.rs` 声明，bench 的模块映射不含它）。

### 4.1 逐模块条目

| 模块 | 原行 | T | 变换 | 备注 |
|---|---|---|---|---|
| 全部 20 个模块 | use 行及内联路径 | T9-import | `crate::` → `crate::ports::raftrs::`；`slog::`/`raft_proto::`/`rand::`/`fail::` → `crate::ports::raftrs::shims::…` | `port_seed.py` 输出：raft 17、raft_log 18、log_unstable 13、raw_node 11、storage 6、tracker 5、progress 1、majority 3、joint 3、errors 1、status 4、util 8、read_only 3、confchange 1、changer 3、restore 8 行 |
| raft.rs | 31, 157 | T9 | 删 `use getset::Getters;`、`#[derive(Getters)]` | RaftCore 上无 `#[get]` 字段，derive 本就无效 |
| raft.rs | 32 | T1 | slog 导入列表去掉 `warn`（宏改由 mod.rs 文本作用域提供：`warn` 与内建属性同名，不能经 `use` 再导出；Verus 的 rustc 又拒绝 `#[macro_export]` 别名） | `port_seed.py` 规则化 |
| raft_log.rs | 22 | T1 | 删 `use …slog::warn;`（同上，`warn` 由 mod.rs 文本作用域提供） | |
| log_unstable.rs | — | — | 仅 T9-import | |
| raw_node.rs | 38–40 | — | 仅 T9-import；`#[cfg(feature = "bytes")]` 为假，`Bytes = Vec<u8>` 分支生效（探针决定 3，零改动） | |
| storage.rs | 31, 35 | T9 | 删 `use getset::{Getters, Setters};`、derive 中的 `Getters, Setters` | RaftState 上无字段属性 |
| tracker.rs | 29, 33–94, 191–210 | T9 | 删 `use getset::Getters;`、两个 derive 中的 `Getters`、7 行 `#[get = …]`；补两个 `impl` 块手写同名 getter（`voters/learners/learners_next/auto_leave`，`conf/votes/max_inflight`，返回 `&T` 与 getset 一致） | +16 行 |
| tracker/{progress,inflights,state}.rs | — | — | 仅 T9-import（inflights/state 零改动） | |
| quorum.rs, quorum/{majority,joint}.rs | — | — | 仅 T9-import（quorum.rs 零改动） | T5/T6 留待 A2 |
| config.rs | — | — | 零改动 | |
| errors.rs | 7, 5–50, 69–85 | T8 | 删 `use thiserror::Error;`、两个 derive 中的 `Error`、17 行 `#[error(…)]`、4 处内联 `#[from]`；手写 `Display`（消息逐字同原 `#[error]` 串）、`std::error::Error`、4 个 `From` impl | +55 行 |
| status.rs | — | — | 仅 T9-import | |
| util.rs | 9, 16, 91–119 | T1 | 删 slog KV 导入 2 行与 `FormatKeyValueList`/`format_kv_list`（29 行，仅供 `fatal!` 渲染 KV） | 留 2 行注释标记 |
| read_only.rs, confchange.rs, confchange/{changer,restore}.rs | — | — | 仅 T9-import | gate 模块，A2 保持 external |
| raft.rs（A3） | `Raft` 结构 | ghost | 加 5 个 ghost 字段 `log`/`c`/`votes_g`/`match_g`/`next_g`（编译期擦除） | coupling.rs 的 α 视图与 ghost log |
| raft.rs（A3） | `poll`、`step_leader`；quorum/{majority,joint}.rs `vote_result` | ghost | 各加一个 `Ghost(..)` 参数（campaign 标志 / 组开启前的日志 / 计票函数的规约镜像），运行时擦除 | 见预审 §6.1 |
| raft.rs（A3） | `maybe_send_append` | T3 | `raft_log.entries(next, self.max_msg_size, ..)` → `entries_opt(next, Some(self.max_msg_size), ..)`：`Option` 参数的孪生函数，合同里才能说"`max_size_per_msg == 0` 时至多一条" | `entries` 本身改为调用 `entries_opt` |
| raft.rs（A3） | `send_append_aggressively` | T3 | `while cond {}` → `loop { …; if !cond { break } }`（调用与判定之间放 ghost 记账） | 同语义 |
| raft_log.rs（A3） | `slice` 的 store 早返回分支 | T3 | 返回前再调一次 `limit_size`：对遵守 `limit_size` 规则的 store 是恒等，使"至多一条"对任意 store 可查 | |
| tracker.rs（A3） | `record_vote` | T3 | `votes.entry(id).or_insert(v)` → `if !contains_key { insert }`（Entry API 无 vstd 规约） | 同语义 |
| tracker.rs、quorum.rs（A3） | `vote_result` 闭包、`AckIndexer::acked_index` | T3 | `get(&id).cloned()` → `match get(&id) { Some(v) => Some(*v), None => None }` | `Option::cloned` 对借用值无精确规约 |
| shims.rs（A3） | `sort_index_desc` | 受信 ensures | 多一条置换见证（`is_perm`）：commit-index 的多数派证明用 | external_body |
| eraftpb.rs（A3） | `PbMessage` | spec | 加 `size_positive` 规约方法；`Entry::compute_size` ensures `index > 0 ⟹ r > 0` | `limit_size` 的一条界 |
| storage.rs（A3） | `Storage::entries` | 受信 ensures | 范围内读取不报 Compacted/Unavailable（可报 LogTemporarilyUnavailable）；结果非空 | raft-rs 文档合同 |

### 4.2 模块进度

| 模块 | 原行数 | 状态 | 逐字保留 | 备注 |
|---|---|---|---|---|
| eraftpb.rs / shims.rs / mod.rs | (自有) | 编译通过 | n/a | |
| errors.rs | 174 | 编译通过 | 86% | thiserror 手写 |
| config.rs | 218 | 编译通过 | 100% | |
| util.rs | 178 | 编译通过 | 80% | KV 格式化删除 |
| status.rs | 53 | 编译通过 | 92% | |
| storage.rs | 812 | 编译通过 | 99% | PortStorage 单态化留 A2 |
| log_unstable.rs | 556 | 编译通过 | 97% | |
| raft_log.rs | 1904 | 编译通过 | 99% | A2 义务大户 |
| quorum.rs + joint + majority | 74+98+255 | 编译通过 | 100/96/98% | T5/T6 留 A2 |
| tracker.rs + progress/inflights/state | 388+411+426+40 | 编译通过 | 96/99/100/100% | |
| raft.rs | 2966 | 编译通过 | 99% | |
| raw_node.rs | 840 | 编译通过 | 98% | |
| read_only.rs, confchange/* | 136+472 | 编译通过 | 见 port_diff | gate |

A1 验收 = 全部模块在 `verus --compile` 下编译通过 + 本表覆盖全部 removed 行。**已达成（2026-09-07）。**

## 5. A2：exec 层契约（模块进入 `verus!`，2026-09-07）

A2 = 逐模块进入 `verus!`，清 exec 义务（溢出 / 越界 / unwrap / panic），零协议 ghost。收口 **1742 项
0 错误 0 注记**（A1 收口 1256）；逐字保留 **91%**（`scripts/port_diff.sh`），新增行几乎全是规约与证明。
仍 `external_body` 的函数全部是门外路径或受信构造：raft.rs 24 个（快照 6、ReadIndex 1、confchange 3、
group commit 3、transfer 1、batch 1、inflight 内存调优 3、`new` / `with_default_logger`、`mut_prs` /
`mut_store` 的 final 式模型、`campaign(&[u8])` 包装、`campaign_transfer_context`）、raw_node.rs 只余
`new`、read_only.rs 的方法 6 个、confchange/ 整个模块（roadmap §2 按开门代价分类）。

**机制决定**（均有探针依据）：

- **Verus 接受 trait 泛型和 Deref 读**：`T: Storage` 保留；`Raft<T>` 经 Deref 读 RaftCore 字段的 388 处
  原样保留；只有 DerefMut 写不可建模，去掉 `impl DerefMut`（T4-a）后由 rustc 精确报出 73 个写入点，
  改为 `self.r.x`（T4-b，`scripts/port_deref_writes.py`）。探针原计划的整体单态化和 Deref 摊平**不做**。
- **panic 家族**：`fatal!/assert!/assert_eq!/debug_assert*/unreachable!/panic!` 在 mod.rs 文本作用域影子
  定义为调用 `shims::abort(msg) -> !`。A2 时 abort 无 requires（受信，B7）；A5 改为 `requires false`（§6）。
- **vstd 缺口用 shim 补规约**（`shims.rs` verus! 块）：`Vec::capacity`（`len <= r`）、`HashMap::get_mut`
  （按 vstd `vec_index_mut` 的 `final()` 形式建模）、`keys_of/set_to_vec`（键快照）、`sort_u64_asc /
  sort_index_desc`（T6，排序 + 置换见证）、`cmp::min/max`（带契约的 exec 函数）。
- **Verus 子集实测不支持**（T3 改写点）：`iter().map/collect/enumerate`、`mem::take`、`cmp::min/max`、
  `is_ok_and/is_some_and`、`Option::map(闭包)`、`sort_*`、`to_vec/drain/retain`、`[a..]/[..b]` 切片、for 里的
  `continue`、for 头的元组模式、返回类型里的 `'_`、`Box<dyn A+B>`、`std::io::Error`、`String::len`、派生的
  `Default/Clone`（须手写）、含私有字段的结构体在 open spec 里不可访问字段。
- **不变量风格**：`type_invariant` 走不通（vstd 的 Vec 变异方法未标 no_unwind），用显式 `wf()`
  requires/ensures 传递。

**按模块的义务处理要点**：

| 模块 | 要点 |
|---|---|
| eraftpb.rs | 手写 Default；take_*/mut_* external_body + ensures；compute_size external_body（原版同样不查溢出） |
| tracker/{state,inflights,progress}.rs | 环形缓冲 `wf`（窗口在 buffer 内、cap ≤ usize::MAX/2）；`+1` 站点前置 n < u64::MAX |
| quorum.rs / joint.rs / majority.rs | T5 去 unsafe 栈数组（改 Vec，n ≤ 7）；T6 排序 shim；闭包参数 `requires forall id. check.requires((id,))` |
| util.rs / tracker.rs / config.rs / errors.rs | limit_size 的 take_while 改循环；`iter_mut` 改键快照 + get_mut；`validate` external_body + 校验结果作 ensures（`2 * election_tick` 前置）；`Io/Other` 载荷改 String |
| storage.rs | Storage trait 带 `spec fn wf / spec_first_index / spec_last_index` 和方法契约；MemStorage 去 Arc/RwLock（T7，单线程）；快照 / 压缩（gate）external_body；`append` 连续性证明 |
| log_unstable.rs / raft_log.rs | `wf`：offset 连续、有快照时 offset = 快照索引 + 1；`term(0)` 必为 0 的链条；`scan`（FnMut 回调）与 `all_entries` 留块外。复查修正（2026-09-08）：`maybe_commit / maybe_persist` 的 `is_ok_and` 改写曾把 `term()` 提到 `&&` 之前无条件求值（多一次 storage 读，且对非 Compacted/Unavailable 错误会 abort），改回嵌套 if 恢复原版短路顺序；`shims::rand` 改为 OS 熵播种 |
| raft.rs | `RaftCore::wf / Raft::wf`、`headroom / index_headroom`、`step_pre(m)`；`iter_mut` 循环改键快照 + `lemma_wf_insert`；`campaign` 字节串标签改 `CampaignType` 枚举（外部包装保留签名）；`poll ↔ campaign` 互递归与 `send_append_aggressively` 的循环标 `exec_allows_no_decreases_clause`（不证终止，记账）；`append_entry(&mut [Entry])` 改 `&mut Vec<Entry>`（T5）；`Structural` derive（T9）；`step_leader` 的提案循环（含 confchange 解析）逐字移入 gate 辅助函数 `check_conf_change_proposals`（external_body + 帧契约）；`has_unapplied_conf_changes` 把 `scan` 的分页循环写开（T3） |
| raw_node.rs | 全部进验证区（`new` 除外）。`RawNode::wf`；API 前置：`tick / campaign` 需 `headroom`、`propose` 需 `index_headroom`、`step(m)` 需 `step_pre(m)`、`advance*` 需 `records` 非空且 `!auto_leave`；`mem::take → take_vec`、`drain / while let front()` 改 pop_front 循环；Ready/ReadyRecord/LightReady 手写 Default |
| status.rs / read_only.rs / confchange | 块外 / 类型进块方法 external / 永久 external（门外） |

**暴露到 API 的契约**（A3 接过去，A5 再加一批）：`headroom / index_headroom`（2^64 次选举 / 条目后
raft-rs 会回绕，以前置条件暴露）；`step_pre(m)`（网络边界的消息有效性：`m.term < MAX`、MsgHup 需
`promotable`、MsgAppend 需 `append_msg_wf`、MsgReadIndex 需带条目、…，全部由 `valid_incoming` 判定）；
`advance*` 的 `records` 非空（"advance 必须跟在 ready 之后"）；`Raft::new` 的受信假设（`hard_state.term
< MAX`、`confchange::restore` 保 wf、起始状态）；`RawNode::new` 的 `config.applied < MAX`；饱和运算：
`election_elapsed / heartbeat_elapsed += 1`、`UncommittedState` 的字节求和、`max_number += 1`。

**A2 撞出的潜在 panic / 溢出，按可达性**（判定三问：入口是否 public、违反输入能否由网络或一次合法
API 调用产生、项目是否文档化了该义务；细节与见证在 `findings.md`）：`n + 1`、`start + count`、
`entries_size` 累加、tick 计数器需 2^64 次事件，不算；`2 * election_tick` 需 `election_tick >
usize::MAX/2`，配置校验缺失，价值低；`advance` 不跟在 `ready` 之后是文档化契约，不算；`send_append(to)`
要求 `to` 在 progress 内，API 契约缺陷；`MsgReadIndex` 不带条目崩 leader——**A5 见证**（findings #2）；
`maybe_commit` 的 `get_mut(self_id).unwrap()` 与 Specula #3（leader 自我移除后不 step down）成链，
门内靠 `voters ∋ self.id` 假设掉，**留到 A9** 由验证器在真实语义下标出；非 voter 收 `MsgHup`（`hup()`
不检查 `promotable`）待定。上游 `step()` 没有任何入参校验，`valid_incoming` 是本端口自加的，对外表述
时必须区分。

## 6. A5：panic-freedom 结账（2026-09-22）

**做了什么。** `shims::abort`（`fatal!` / `panic!` / `assert!` 的唯一出口，原 B7 "受信 abort"）改为
`requires false`：每一处 abort 从此是一条证明义务，验证器必须证明它不可达，或者由我们写出它需要的前提。
全 crate（pinned 0.2026.08.02）**1833 verified / 0 errors**；端口内新增 `[0b-0]`（= A5）标注 136 行，全部是
契约（requires / ensures / 循环不变量）与证明块，无逻辑改写。**受信残留只剩两处**：`inflights.rs` 的两条
`debug_assert!` 容量断言（`incoming_cap.is_none()`、`buffer.capacity() == 0`）走 `abort_alloc`
（`external_body`）——vstd 只把 `Vec` 容量建模为 `len <= cap`，这两条无法陈述，且仅 debug 构建生效。

**被显式化的假设（原来藏在"受信 abort"里，现在是契约）**，按入口分：

| 假设 | 内容 | 落点 |
|---|---|---|
| 存储同步 | **存储同步**：`Storage::synchronous()`（`MemStorage` = `!trigger_log_unavailable`），`entries()` 对日志内区间必返回 `Ok`；`next_entries*` / `has_unapplied_conf_changes` 的 `fatal!` 依赖它 | `gate_base`、`new_gated` 要求；trait 新增 spec fn |
| B22 | 心跳的 `commit <= last_index`（`commit_to` 越界 abort；正确 leader 发 `min(matched, committed)`） | `step_pre` + `valid_incoming` |
| B23 | **投票胜出时日志已持久化**（`become_leader` 的 `assert_eq!(last_index, persisted)`）：Candidate 收 VoteResponse ⟹ `persisted == last`；单 voter 节点收 MsgHup / MsgTimeoutNow（或 tick 到期）⟹ 同上 | `step_pre` + `valid_incoming`（`incoming_len() != 1 ∨ persisted == last`）；`RawNode::tick` / `campaign` 要求 `singleton_persisted` |
| ready/advance 配对 | **`ready_matches(rd)`**：`advance*` 收到的就是上一次 `ready()` 交出的那份且期间没 step——编号等于最后一条 record、`rd.hs` 等于 `ready()` 算出的、非 leader 的 outbox 为空 | `advance` / `advance_append` / `advance_append_async` / `advance_checked`、`commit_ready` |
| 当选时无待持久化 record | `ready()`：刚当选 leader 时没有仍待持久化的条目 record（raft-rs 注释："投票消息在持久化之后才发"） | `ready()` 前置 |
| apply 游标 | **apply 游标**：`raft_log.applied <= commit_since_index <= committed` 进 `RawNode::wf`；`advance_apply_to(idx)` 要求 `applied <= idx <= commit_since_index` | `wf` + 前置；`Raft::step/tick/ping` 等 25 个函数 ensures 增 "applied 不变、committed 单调" |
| persist 记录含 term | `persist_records_ok` 增 term 子句（`stable_entries` 也查 term），`persist_records_check` 同步 | raw_node.rs |
| 非 Follower 任期 ≥ 1 | 非 Follower ⟹ `term >= 1`（`send` 的"投票类消息必带任期"） | `gate_role` |

其余是内部契约（不出 `RawNode` 边界）：`send` 的任期规则、`vote_resp_msg_type`、`update_state` /
`is_paused` / `prepare_send_entries`（非 Snapshot 态、窗口未满）、`become_candidate` / `become_pre_candidate`
非 Leader、`become_leader` 的空条目永不被拒（`maybe_increase_uncommitted_size` 的 ensures）、`load_state`
的 commit 区间、`commit_to` / `applied_to` / `maybe_append` / `append` / `slice` / `entries` /
`must_check_outofbounds` 的区间、`stable_entries` / `stable_snap` / `maybe_persist_snap` / `restore`、
`has_unapplied_conf_changes` 的分页循环、`find_conflict_by_term` 在未压缩日志里必有答案、
`set_randomized_election_timeout` 的区间。

**验证器标出的站点与见证**：7 处标出，2 处在上游 ad13f3d 上见证 panic（首次 `advance()` 在
`config.applied > hard_state.commit` 启动后；`MsgReadIndex` 空条目），其余 5 处是宿主契约或测试接口。
第一处的标出方式值得记：把 gate 的 `c.applied == 0` 放宽、把 `Raft::new` 的信任契约按函数体补精确后，
验证 `raw_node` 得到且只得到一条错误——构造函数证不出 `commit_since_index <= committed`。逐条判定、
影响与修法在 `findings.md`（英文，可外发）；见证测试在 `scripts/bench/raftrs/origbench/tests/witness_0b1.rs`。
`maybe_commit` 的 unwrap 不在此列，留到 A9。

**被证明不可达（门内）的 abort**，即不需要任何新对外假设：`maybe_append` 的 `conflict <= committed`、
`truncate_and_append` 越界、`find_conflict_by_term` 的 `None`、`has_unapplied_conf_changes` 的两处、
`become_candidate` 自 Leader、`vote_resp_msg_type`、`prepare_send_entries` 在 Snapshot 态或满窗、
`MsgTransferLeader` / `MsgReadIndex` 转发（门外类型）、`become_leader` 的空条目被拒、`stable_entries` /
`stable_snap` 不匹配（`persist_contract` 已含）、`next_entries` 的存储失败（存储同步）。

**自我限定。** (1) 存储同步、B23、ready/advance 配对、当选时无待持久化 record 都是宿主契约：本端口把它们写成 `RawNode` 入口的前置条件并在
`valid_incoming` 里可判定的部分做了判定，但 `RawNode::new` 仍 `external_body`，它的 `wf` 后置里
新加的 apply 游标子句是**信任**的——这恰是 findings #1 的位置。(2) 对拍与基准不受影响：全部改动是契约，
无一行执行逻辑变化（diff-2 规则）。

### 6.1 A7-1：门外消息放宽（2026-09-22）

E1 从"队列里每条消息都是建模类型且在 log 里有 Send"放宽为"建模类型的消息才需要"（`coupling.rs`
的 `wire_msg_ok`）；`step` 开 Recv 组的判据从 `m.term != 0` 改为 `modeled_msg_type`（门内二者一致，
证明里断言了这一点）。新增引理 `lemma_wire_ok_unmodeled`。方法层与组合定理零改动：网络只由 log
里的 Send 构造，非建模消息从不进 log。这是 pre-vote、提议转发、leader transfer 三项共用的前置。

### 6.2 A7-2：pre-vote + priority（2026-09-22）

配置门开 `pre_vote`、`priority`（§3.3 两行）。spec 侧见 `../spec/raft-spec.md` §1 的更正段；耦合层的
落点见 `coupling.md` §3.1–§3.2 的 A7-2 表。验证器在端口侧标出三处，全部是排期时预告过的：

| 站点 | 验证器的义务 | 处置 |
|---|---|---|
| `step` 拒绝 PreVote 后 `send()` 的 term 断言 | `self.term == 0` 时应答 term 0 | raft-rs #511（Specula 已报）；**B25** 宿主契约，`valid_incoming` 丢弃 term-0 节点会拒绝的 pre-vote；`findings.md` Finding 3 |
| 拒绝 PreVote 路径上的 `maybe_commit_by_vote` | `LCommitByVote` 的 `vote_term <= current_term`，`m.term` 是候选人任期 + 1 | 试过放宽 spec：commit 见证 `ServerCommitPrefix` 的任期界被 `log_induction_agree` 的 stale-append 分支消费，放宽即 H4 捷径失去论证（`ResponsesAgree` 反例可构造：跨任期继承的 commit 对中间任期 leader 不成立）。保留 spec，**B26** 挡在边界；`findings.md` Finding 4 |
| `(check_quorum ∨ pre_vote)` 下对低任期 leader 回 `MsgAppendResponse` | 建模类型的发送要有 spec 动作，`LRejectAppendEntries` 的包是 `success:false`，raft-rs 发的是非拒绝、index 0 | 视图：`success = !reject ∧ index > 0`（index 0 不声称 match）；spec `LRejectAppendEntries` 加第四守卫 `prev == 0 ∧ !has_entry`（prev 0 的空 AE 也可答 0 拒绝：`s_ == s`）；同一视图让 `handle_append_entries` 对空 AE 的接受应答也闭到这条。试过的另一条路（心跳应答改 `success:false`）在安全证明里级联到 `accept_post` 与 refinement oracle，放弃 |

其余改动：`term_prelude_msg` 把 PreVote 与同意的 PreVoteResponse 排除在"前奏之后 `m.term == term`"
之外；`reset` / `become_follower` 只在建模值变化时写 ghost（`vg_changes` / `role_changes`），PreCandidate
的进出才不留无法闭合的 stutter 段；`role_inv` 加 Follower / PreCandidate ⟹ `votes_g == ∅`；
PreCandidate 赢后对本消息 `reopen_recv_if` 再 `settle`（证书不依赖"拒绝应答不可能赢"的计票事实）；
`reset` / `become_follower` 新增"无建模变化 ⟹ log 不变"的 ensures；`poll` 加 `rlimit(60)`。
结果：pinned 1837 项 0 错误、自动 trigger 0；rolling 同；差分测试 32/32（§8，cfg 1 开着 pre_vote）。

### 6.3 A7-3：group commit（2026-09-22）

prove-or-find 的结果是 **prove**：tikv 的 group commit 在证书内被证安全，spec、方法层、安全证明零改动。

- **一条引理，如预期**。`MajorityConfig::committed_index` 的 A3 见证原来只对 `!use_group_commit`
  给出"多数派 ack ≥ 返回值"；group 分支的三个出口——`min(m.index, quorum_index)`、单 group 时的
  `quorum_index`、多 group 时的 `matched.last()`（排序后最小的 match）——都不高于多数派位置
  `quorum_index`，见证按 `lemma_witness_weaken`（同一 w，界降低）搬过去。ensures 去掉
  `!use_group_commit` 前件，`JointConfig::committed_index`、`ProgressTracker::maximal_committed_index`
  同步；leader 的 `maybe_commit` 闭 `LAdvanceCommitIndex` 的证明一行没改。
- **门**：`gate_base` 去掉 `!group_commit`；`enable_group_commit` 从 `outside_gate()` 变为验证过的
  入口（`inv` 进出），`assign_commit_groups` / `clear_commit_group` / `check_group_commit_consistent`
  三个 R1 external_body 转为验证（T3：`if let Some(pr) = get_mut(..)` 改键检查 + `get_mut`，`iter_mut`
  改键快照循环）。`commit_group_id` 只进 `committed_index` 的分组比较，不进任何视图：
  `lemma_inv_after_group_change` 证一次赋值保 `inv`。
- **一处 API 契约（B27）**：`assign_commit_groups` 对每对 `(peer, group)` 断言 `group > 0`（上游文档
  也这么写）；`abort` 带 `requires false` 后成为 requires。不是缺陷，是输入契约。
- **差分测试**：新增 cfg 2 = 默认配置 + `enable_group_commit(true)` + 三个 group（1,2 | 3,4 | 5），
  §8 的矩阵变成 n ∈ {3, 5} × 3 配置 × 8 种子。

### 6.4 A7-4：提议转发 / leader transfer / check_quorum（2026-09-22）

配置门开 `check_quorum`、`disable_proposal_forwarding`（§3.3），`MsgTransferLeader` /
`MsgTimeoutNow` / `MsgCheckQuorum` 出 `gated_msg_type`；`RawNode::transfer_leader` 成为验证过的入口。

- **spec 加一个动作 `LAbdicate`**（`../spec/raft-spec.md` §1）：Leader 同任期退成 Follower，清计票，
  不发包；LNextAtomic 21 → 22 支。安全证明：`invariants.rs` 对 LNextAtomic 的逐支论证自动通过；
  kind 层加 `Abdicate` 与 LoseElection 同形的 arm；两处 rlimit 悬崖（`lemma_scp_commit_by_vote`
  拆出 `lemma_commit_by_vote_facts`；端口 `handle_append_entries` 的 rlimit 提到与 `step` 相同）。
- **check_quorum**：`tick_heartbeat` 的 `MsgCheckQuorum` 自投是本地消息，`step_leader` 里
  `check_quorum_active` 为假时开 Tick 组、`become_follower(term)`、闭 `LAbdicate`。活跃度扫描
  `quorum_recently_active` 只动 `recent_active`（不进任何视图，`lemma_inv_after_recent_active`）。
  lease 下忽略投票（`in_lease`）的路径原来是死码，现在 `settle` 回滚该消息的组。
- **分派按建模类型而非任期**：`step_*` 的前置从 `m.term != 0 ⟹ Recv 组已开` 改成
  `modeled ⟹ Recv 组已开、!modeled ⟹ log 已闭`（A7-1 只放宽了 E1，分派仍靠 term 与 modeled 的巧合）。
  两种 transfer 消息带任期但不建模，这才把巧合拆开。
- **leader transfer**：`handle_transfer_leader` 从 R1 external_body 转为验证（T3：`get_mut` 只读改
  `get`，`RaftCore::send_append(to, pr, ..)` 改同体的 `send_append(to)`）；`send_timeout_now` 是零语义
  发送；目标节点 `hup(true)` → `campaign_kind(Transfer)`，与 A3 的 `LTimeout` 同段。
- **验证器标出两处，都是边界条件**：**B28** 两种 transfer 消息的任期不高于本节点（否则前奏会在没有
  收到建模包的情况下 step down，模型无此步）；**B29** 带任期的转发 `MsgTransferLeader` 到达一个认得
  leader 的 follower 时会被再次转发而 `send` 断言 "term should not be set"——它只会到达它指名的 leader
  或任期已过的节点，正确运行不可达；作为输入校验记录（`findings.md` 非缺陷表）。
- **差分测试**：cfg 3 = cfg 1（pre_vote + check_quorum）+ 每步 1/40 概率对随机节点发起
  `transfer_leader(随机目标)`；§8 矩阵 n ∈ {3, 5} × 4 配置 × 8 种子。

### 6.5 A7-5：batching，BR1 + BR2（2026-09-22）

配置门开 `max_size_per_msg`（§3.3）。spec、方法层（`ghost_log.rs` / 组合定理）、安全证明零改动；
全部在耦合层：`coupling.md` §2.2 的两段。要点：

- **E1 从函数变关系，但保持无量词**：`wire_recorded` 原来是一个 `exists`，改成对分量数递归的
  `comps_recorded_in`。第一版用嵌套 `forall` 写，`wire_ok` 在相等的两个 `Raft` 值之间传不过去
  （嵌套量词实例化），全文件 16 处失败；改递归后按同余自动传递。
- **分解引理拆成三条**：`lemma_matched_entries`（冲突前的 entries 逐位匹配）、`lemma_comp_guards`
  （第 j 个分量的守卫）、`lemma_comp_after`（第 j 步后的日志与 commit），归纳只做串联；
  一整条写法撞 rlimit。
- **接收侧钩子 `ghost_accept_append`** 的前置是 `inv_mid` 去掉 `coupled`（exec 写已发生、log 未
  跟上）加"写前视图 = `rl0` 的日志与 commit + 其余同当前"。
- **B6 退役**；`append_msg_wf` 保留连续性、索引空间与任期 > 0（B10 / B16）。
- 差分测试 cfg 1 / 3（`max_size_per_msg = 1024`）里的多条 entry 追加从此在证书内。

**BR3（`batch_append` / `try_batching`）：不做，`batch_append` 留在门外（B30）**。读 `try_batching`
时发现它按 `msg_type == MsgAppend ∧ to` 找队列里已有的消息合并，只用 `is_continuous_ents` 检查连续性，
而这个检查对**空**消息恒真：队列里一条尚未被 `ready` 取走的空追加（prev = p，commit 载体）在
`next_idx` 被拒绝响应退到 p 之下后，会被并入 p 之前的 entries，wire 上出现 `index = p、entries 从
q < p+1 起` 的 MsgAppend。上游见证 `witness_0b1.rs::batch_append_merges_into_empty_append_at_a_different_prev`
（leader 侧复现这个形状）。**不是缺陷**：上游 follower 逐条按 entry 自带的 index 校验——在 p 匹配的
follower 已经持有那些 entries（no-op，commit 也不会越过 p，因为合并时 leader 的日志就止于 p），
不匹配的在 p 拒绝；见证的后半段两种 follower 都不崩。**但 spec 没有这种形状的包**（AppendEntries 的
载荷紧接 prev），E1 记不下它，`append_msg_wf` 在边界会丢弃它，差分测试会分叉。要把它纳入证书，
得给视图加一条"载荷不超过 prev 的追加读作空追加"的规则并证明 follower 的 exec 效果与之一致
（需要 leader 侧的 `commit <= p` 事实，follower 无从得知）——超出 A7 的成本。`batch_append` 不是
默认配置，留门外。此外 BR3 原计划的"修改即重发"本身不难（`ghost_emit` 改为对"变过的"消息重记），
留待需要时做。

### 6.6 A8：ReadIndex，强的一档（2026-09-23）

`MsgReadIndex` / `MsgReadIndexResp` 出门（§3.2 的 gate 表相应缩短），`read_only.rs` 六个方法进验证区
（`new` / `add_request` / `recv_ack` / `advance` / `last_pending_request_ctx` / `pending_read_count`），
`handle_ready_read_index` 进验证区，`RawNode::read_index` 进门。spec 侧见 `spec/raft-spec.md` §1 末与 §4
（四动作三消息、定理 `ReadsLinearizable`）；耦合见 `coupling.md` §2.1 三行、§4 五行、B31–B33。要点：

- **`read_only.rs` 的数据结构**：`VecDeque<Vec<u8>>` 直接用 vstd 的规约（`push_back` / `pop_front` /
  index；`back()` 无规约，T3 改为末位索引）；`HashMap<Vec<u8>, ReadIndexStatus>` 靠一条 T7 公理
  `axiom_vec_u8_obeys_key_model`（vstd 文档要求非原始 key 类型由用户声明；`Vec<u8>` 的 hash / `==` / clone
  都按字节，正是 key model 的三条）及其推论 `lemma_vec_u8_same_key`（字节相同即同一 key）。切片 key 的查找
  vstd 只对"拥有型 key"建模，T3 改为先 `to_vec` 再查（每次一次分配）。`advance` 的
  `iter().position(closure)` 改为索引循环（闭包里的 `fatal!` 保留，`wf` 下证不可达）；`recv_ack` 返回
  acks 的拷贝而非引用（T3）。结构不变量 `ReadOnly::wf`：队列恰好列出 map 的 key、各一次、每条状态的
  请求载荷就是它的 key。
- **视图 V4**：`reads_view = queue.map(i ↦ {ctx_view(ctx_at(i)), status.index, origin ← req.from, acks ↦ rank})`，
  `served_ctxs` 是 ghost 影子 `served_g`（raft-rs 不记已答复的 context）；`reset` 把两者清空并按需
  记 `Set`。`ctx_view` 是字节串到 int 的单射（基 256 移一位编码，`lemma_ctx_view_injective`）。
- **捆包视图再用一次（BR1；2026-09-25 撤掉，见 §6.12）**：带 context 的心跳 = `[AppendEntries 心跳, ReadProbe]`，其应答 =
  `[AppendResponse, ReadAck]`；`msg_view_count` 以 context 非空区分。follower 侧 `handle_heartbeat` 把两个分量
  各记一段（`LFollowerHeartbeat`、`LReadAck`）**再**做 wire push（`lemma_wire_ok_send2`：E1 只要求"队列里
  的消息已被记录"，记录先于入队合法）。leader 侧 `handle_heartbeat_response` 的第 0 分量组仍回滚，第 1
  分量开 Recv 组（拆成 `handle_read_ack`，与 `step_leader` 的读臂 `step_leader_read_index` 一样是为了
  rlimit）：`recv_ack` 找不到则回滚，找到则 `[pending_reads]`，`has_quorum` 为真再 `advance`
  → `[pending_reads] [served_ctxs]` → 逐条 `MsgReadIndexResp`（`Send`），闭合到 `LReadRecvAck`。
- **两个字段带来的证明返工**：`LState` 多了 `pending_reads` / `served_ctxs` 之后，端口里每个写出
  全字段状态字面量的地方（`become_*` / `reset` / `poll` 的 `replay` 契约、`append_state` 的分解形状
  `decomp_shape`、`lemma_comp_action`）都要补这两个字段；非 leader 处的动作断言（`LLoseElection` /
  `LTimeout` / `LFollowerHeartbeat` / `LFollowerStaleAppend` / `LGrantVote`）靠 `role_inv` 的
  "非 leader 读状态为空"取得 `=~= Seq::empty()`。三处 Verus 现象值得记：递归 spec 的展开只有 1 格
  fuel（`append_groups(0) == l`、`read_responses(term, [])` 都要单独 `assert` 才展开）；循环体里只有
  不变量可用，循环前对未修改 ghost 变量的推论（`pre_adv.voters() == voters`）要写进不变量；
  `send_heartbeat` 的 `context.into()`（`Arc::from`）没有 vstd 规约，改用 `set_context`（T3）。
- **`has_quorum` 的规约改成 iff**：spec 的"未达多数派则不弹出"需要另一方向。`MajorityConfig::vote_result`
  的计票循环从 `for v in voters.iter()` 改为快照循环（T3），循环后才能把计数与整个 voter 集关联；
  `JointConfig::vote_result` / `ProgressTracker::has_quorum` / `is_singleton` 在 outgoing 为空（门内）时给
  精确规约。
- **组合定理的路由**：`ReadIndexResp` 由消息自带的 `origin` 路由（`pkt_dst`），leader 是在处理某个
  follower 的回声时答复第三方的读，`dst_ok` 对 `ReadRecvAck` 不钉目的地；`LReadRequest` 守卫 origin 是
  server，`read_settle_ok` 的弹出守卫再要一次。
- **spec 文件拆分**：读动作放 `read_index.rs`（transpiler 解析 `raft.rs` 全文，其解析器不认 `#[trigger]` /
  `choose`）；`raft.rs` 只加两个 `LState` 字段，所有列全字段的动作补 `pending_reads` / `served_ctxs`
  （角色变化处清空、其余照抄），transpiler 为 `Seq<LReadReq>` 字段的空字面量逐字段注入
  `lemma_empty_<field>_map`（原来只注入字典序第一个 struct-vec 字段的）。
- 差分测试 cfg 4（`pre_vote + check_quorum + max_size_per_msg`，随机 `read_index`，Ready 打印
  `read_states`）。

### 6.7 A9-1：单节点成员变更，第一刀——静态配置下的端口（2026-09-24）

spec 与安全证明先落地（`../spec/raft-spec.md` §7）；端口这一刀只把"配置作为状态"接进耦合层，**配置本身仍是
静态的**（门：`enter_joint()` 为 None，voters 即全集），成员变更的动作、`EntryConfChange` 的解码与
`apply_conf_change` 留到下一刀。改动：

- **耦合层**（coupling.rs）：`config_view` = `range(0, N)`，`conf_index` 影子恒 0；`c_bound` 加
  `init_config == range(0, N)`；`RawNode::new` 里 `load_config()`——构造后立即记一个自发的闭合段
  `Tick, Set(Config), Close(LoadConfig)`（`LLoadConfig` 是 refinement 目标动作，无 transpile），所以
  `new` 的后置从"ghost log 为空"改为"fully_closed"。四条新引理：`lemma_votes_view_in_config`（投票视图落在
  配置内）、`lemma_my_id_in_config`、`lemma_log_view_no_conf`（门内日志无配置条目）、`lemma_timeout_ok`
  （hup 守卫 `timeout_ok`）；`lemma_quorum_on_view` 与单节点读的引理按 `read_quorum_reached` 的新形
  （按配置交集计数）改写。
- **raft.rs**：`become_leader` 前证 `election_quorum_ok`（投票 ∩ 配置 = 投票）；`poll` 的 Timeout 段关闭
  前证 `timeout_ok`（段起点的配置与日志就是本节点的）。diff-2 lint：0 处未登记。
- **实验宿主**（implementation/Raft/ghost_log_exp.rs）同样在构造里记 LoadConfig 段，`c_bound` 加
  `init_config == servers ∋ my_id`，inv 加"计票只含 peers"；`replicator_set` 改按 `s.config` 过滤。
- **transpiled 宿主**（host.rs）：`CInit` 后调手写的 `CLoadConfig`（membership_helpers.rs）；同文件的
  `config_members` 是**受信残留一处**（`external_body`：HashSet 迭代每键一次，vstd 有此规约但验证
  for 循环不值得），与 `hashsets::hashset_to_vec` 同级。

### 6.8 A9-1：单节点成员变更，第二刀——动态变更的端口路径（2026-09-24）

第一刀之后配置仍是静态的；这一刀把 raft-rs 的单节点变更代码接进 ghost log 并证 refinement。
形态与账：

- **α 视图**（alpha.rs、raft_log.rs、storage.rs）：`Storage` 多一条 `spec_entry_type`，`RaftLog::log_view`
  的每个位置读 (term, type, data)，配置条目按 codec 的抽象读法 `spec_cc_v1/v2`（uninterp，与 `eraftpb.rs` 的
  `parse_conf_change_v1/v2` 绑定，**受信契约一处：codec**）解码为 `AddVoter/RemoveVoter{rank}`，命令值取 0
  （`LProposeConfChange` 写 0）；`RaftLog` 多一个 ghost 字段 `universe`（构造时绑到节点的 universe，
  `gate_base` 保持相等）。门外的 conf 类型条目（joint、learner、universe 外的 id、解不开的字节）在视图里读作
  NoChange：raft-rs 把它当配置条目、spec 当命令，两者只在 apply / 提案的前置里相遇（那里它们不可满足）。
- **耦合层**（coupling.rs）：`conf_g` 影子 = spec `conf_index`；`gate_base` 加 `applied <= committed`、
  `0 <= conf_g <= committed`、`log_conf_free(log, conf_g, applied)`（(conf_g, applied] 无配置条目：宿主
  按序 apply 后才 advance）、`conf_g == 0 ⟹ voters == universe`、universe 不含 0；`gate_role` 加 leader 的
  `log_conf_free(log, pending_conf_index, last)`（配置条目都在 pending 之下）与 (pre-)candidate 的
  `log_conf_free(log, applied, committed)`（hup 的扫描结论）。三条都只读日志（第一版写在 `state_view` 上，
  每处写入都要重证，改掉）。`votes ⊆ voters` 与读队列的 `acks ⊆ voters` 放宽为 ⊆ universe（投过票 / 应答过的
  节点可能已离开配置；计票只数 voters：`lemma_votes_view_quorum` 现在给 `votes ∩ config ≥ majority`，
  `lemma_quorum_on_view` 走 `lemma_idx_view_intersect`）。新引理：`lemma_idx_view_remove/intersect`、
  `lemma_match_view_remove/add_fresh/same_progress`、`lemma_log_conf_free_*`、`lemma_timeout_ok`（改要扫描
  结论）、`lemma_confs_applied`。
- **raft.rs**：`check_conf_change_proposals` 从 external_body 转为验证（T3：一条提案一个条目的循环展开、
  reason 字符串改标志）；`append_entry` 对配置条目闭 `LProposeConfChange`（守卫 `confs_applied` 来自
  `pending <= applied` + 两条 gate 子句）；`has_unapplied_conf_changes` 带 ensures（否定答案 ⟹ [lo, hi) 无
  conf 类型条目），`hup` 由此得 candidate 子句并交给 `campaign_kind` / `become_*`（新 requires）；
  `maybe_commit_by_vote` 提交后要么重扫得子句、要么 `become_follower`；`commit_apply` 要 `apply_ok(applied)`
  （宿主契约）；`apply_conf_change` 从 R1 external_body 转为验证：Tick 组闭 `LApplyConfChange`，
  `simple_gated` 受信、`enter/leave_joint_gated` `requires false`（门外），`ProgressTracker::apply_conf` 进
  `verus!`（T3 索引循环，契约 `applied_changes`）；`post_conf_change` 转为验证（T3：`iter_mut` 探测循环改键
  快照、`is_some_and` 改 match），读队列收尾 `settle_reads_after_conf_change` 留 external_body +
  `requires false`（这一刀门外：apply 时 leader 无待答的读；2026-09-25 起已验证，改名 `settle_reads`，见 §6.11）。
- **raw_node.rs**：`apply_conf_change_v2`（验证入口，`apply_pre`）；`advance` / `advance_apply(_to)` /
  `advance_checked` 要 `apply_ok`；`step` / `step_checked` 要 `propose_in_universe`（B34）。
- **门（新行，coupling.md §5）**：B34 配置提案指名的节点属于初始配置（universe 是 ghost，判定不了，是调用方
  契约）；B35 这一刀不覆盖：leader 移除自己、移除最后一个 voter（raft-rs 拒绝）、apply 时有待答的读（2026-09-25 起进门，§6.11）
  （读 quorum 重判是要加的 spec 动作）。
- **差分测试**：cfg 5——随机单节点加减（v1 / v2 载荷各半），宿主按序 apply 再 advance；配置条目按解码内容
  比（两边 codec 不同，字节不可比）；状态行加 voters。
- diff-2 lint：0 处未登记（T3 / T9 标签）。

### 6.9 `skip_bcast_commit` 与两个流控接口进门（2026-09-24）

三项都不改变协议状态，spec 不动。

- **`skip_bcast_commit`**：commit 推进后不专门广播，等下一次发日志或心跳顺带。spec 的发送是"允许"不是"必须"，
  少发一轮就是少走几步。改动：`gate_base` 去掉 `!skip_bcast_commit`，配置门放行，`Raft::skip_bcast_commit` 的
  契约改为保持 `inv`，`RawNode::skip_bcast_commit` 去掉 `outside_gate`。没有证明依赖"commit 推进后一定广播"。
  `handle_heartbeat_response` 因此碰到一次固定版 Verus 的资源上限（与这项无逻辑关系），加 `rlimit(20)`。
- **`adjust_max_inflight_msgs` / `maybe_free_inflight_buffers`**：原来是 `[A2 R1]` external_body，现在验证过。
  T3：`mut_prs().iter_mut()` 改成取 key 快照再 `self.prs.get_mut`，`mut_prs().get_mut` 改成 `self.prs.get_mut`
  （同 `bcast_append`）。新谓词 `Raft::ins_only(pre, post)`（两者只差 `Progress::ins`）和引理 `lemma_ins_only`
  （只换一个 progress 的在途缓冲区，所有不变量保持）；底层 `Inflights::set_cap` / `maybe_free_buffer` 早已验证。
  `adjust_max_inflight_msgs` 加前置条件 `cap <= usize::MAX / 2`（`set_cap` 本来就要求）。
- **差分测试 cfg 6**：`skip_bcast_commit = true`、`max_inflight_msgs = 2`，运行中随机调整某个 peer 的在途上限
  （含 0）或释放缓冲区；n = 3 / 5 各 4 个种子，逐字节一致。
- 顺带修了 A9 以来的三处转译器测试（PR CI 第一次跑分支时暴露）：`LNext` 分析认出"动作 && 守卫"的写法
  （`timeout_ok`），`LSendAppendEntriesStrict` 的参数个数随 `entry_change` 改为 10，model checking 夹具的常量
  从已删除的 `quorum_size` 改为 `init_config`。
- 同时补回 §7 的标题（§6.8 写入时误删）。

### 6.10 spec 精简第一项：pre-vote 机制换成 `CommitInfo`（2026-09-24）

spec 侧删掉 `PreVote` / `PreVoteResponse` 两种消息、`LPreVote` / `LGrantPreVote` / `LRejectPreVote` 三个动作和
`RequestVote` / `VoteResponse` 的 commit 字段，加 `CommitInfo` 消息与 `LShareCommit` / `LLearnCommit`
（设计与取舍见 `../spec/raft-spec.md` §1 末、`roadmap.md` A9 节）。port 版代码这边不改 raft-rs 的一行代码，只动视图和
ghost 记录：

| 站点 | 改动 |
|---|---|
| `coupling.rs` 视图 | `msg_view`：pre-vote 请求 ↦ `CommitInfo{term − 1, …}`，pre-vote 拒绝 ↦ `CommitInfo{term, …}`；`msg_view_count`：投票请求 / 回复 2 个分量（第 1 分量 `ci_view`），pre-vote 同意 0 个；新谓词 `recv_modeled`（零分量消息不开 Recv 组）；`pv_view` → `share_view` / `share_label`；`lemma_reject_vote` 去掉 commit 参数，新 `lemma_share_commit` |
| `campaign_kind` | `poll` 闭 `LTimeout` 之后再开一个 Tick 组记 `LShareCommit`（`share_commit_seg`）；wire 副本按两个分量核对（pre-vote 副本一个） |
| `step` 投票分支 | 同意 / 拒绝回复发 wire 消息**之前**先记 `LShareCommit` 段（同意记 0/0），wire 消息用 `lemma_wire_ok_send2` 按两个分量核对；pre-vote 同意回复零分量（`lemma_wire_ok_copy`），pre-vote 拒绝回复本身就是 `LShareCommit`；`<` 前奏的拒绝同样 |
| `maybe_commit_by_vote` | 统一成"消息的组已闭合 → 重开一个 `Recv(CommitInfo)` 组 → 采纳则闭 `LLearnCommit`，否则 `settle` 回滚"；pre-vote 请求的 `info_term = m.term − 1`；`step_candidate` 的投票回复分支先 `settle` 再调用 |
| `step_pre` / `valid_incoming` | B26 改为 `MsgRequestPreVote ∧ m.term > term + 1 ⟹ !would_commit_by_vote(m)` |
| `step` 的投票分支 | 整臂搬成 `handle_vote_request`（`[port, T3]`，rlimit 120）：多出的两段 share 记录让 `step` 在 rolling 版上过不了 rlimit 200 |
| rlimit | `reset` 30 → 60（两个重复的属性合成一个）；证明侧三处悬崖都是没改过的引理，`StepKind` 变形后 z3 的搜索走了别的路：`lemma_term_records_extend` 拆成选举 / 同 leader / 非 leader 三个引理（非 leader 那支原本在这个模块里怎么都收敛不了，挪到 `log_induction_frame.rs` 逐条证），`lemma_leader_applied_point` 不再 reveal 整个 `election_inv`，改为只解包用到的六条（`lemma_election_inv_conf_facts`），`lemma_follower_commit_prefix_advanced_common` 60 → 150 |

`implementation/Raft`（原 tla-rs 实现）跟着重生成：`host.rs` / `ghost_log_support.rs` / `ghost_log_exp.rs` 里投票消息去掉 commit
字段，`RaftMessage` 6 个变体（`CommitInfo` 在复合层 `LHandleMessage` 里忽略）。

### 6.11 spec 精简第二项：读请求的入队 / 计数 / 答复分开（2026-09-25）

spec 侧加 `LReadAnswer`，`LReadRequest` / `LReadRecvAck` 只剩入队 / 计数（`../spec/raft-spec.md` A8 段末）。port 版代码：

| 站点 | 改动 |
|---|---|
| `answer_reads`（新，`[port, T3]`） | raft-rs 在三处各写了一遍的 `advance` 循环写成一个函数：闭 `LReadAnswer`，在当时开着的组里（Tick 或 Recv 都行） |
| `handle_read_ack` | `recv_ack` 后就闭 `LReadRecvAck`；`has_quorum` 为真再调 `answer_reads` |
| `step_leader_read_index` | `[port, T3]`：单节点也先 `add_request` 入队（闭 `LReadRequest`），再走 `settle_reads`（自己的 ack 是 quorum）；原来的"单节点不入队直接答"删掉。对外效果相同：同一条答复，之后队列为空 |
| `settle_reads`（原 `settle_reads_after_conf_change`，external_body + `requires false` → 验证） | leader 给自己 `recv_ack` 是空操作（`reads_ok` 新增一条：每条待答读的 ack 里都有 leader 自己，`add_request` 放进去的），视图不变、不记 ghost；然后按新配置 `has_quorum`，真则 `answer_reads` |
| `apply_pre` / `post_conf_change` | 去掉"leader 无待答的读"的前置条件；B35 的这一条退役 |

`reads_ok` 多的那一条在 `add_request`（ack = {self}）、`recv_ack`（只增）、`advance`（取后缀）三处各自成立。

### 6.12 spec 精简第四项：读探针搭心跳（2026-09-25）

spec 侧删掉 `ReadProbe` / `ReadAck` 两种消息和 `LSendReadProbe` / `LReadAck` 两个动作，`AppendEntries` / `AppendResponse`
加 `read_ctx` 字段（`../spec/raft-spec.md` A8 段末）。port 版代码只动 ghost 部分，可执行代码一行没改：

| 站点 | 改动 |
|---|---|
| `msg_view` / `send_label`（`coupling.rs`） | 心跳和心跳应答的视图带上 `read_ctx`：context 非空时是 `ctx_view(context)`，否则 0；其他 append / 应答的 `read_ctx` 都是 0 |
| `msg_view_count` / `msg_view_at` / `send_label_at` | 心跳和心跳应答的第 1 分量删掉，带不带 context 都只有一个分量 |
| `lemma_leader_send_action(_at)` | 心跳的 `read_ctx` 守卫由 `leader_send_ok` 原有的一条给出；原来闭 `LSendReadProbe` 的那一支删掉 |
| `handle_heartbeat` | 只剩一段：`LFollowerHeartbeat` 的应答带回 `read_ctx`，然后 wire push（`lemma_wire_ok_copy`）；原来"两个分量各记一段、再 `lemma_wire_ok_send2`"删掉 |
| `handle_read_ack` | Recv 组开在应答本身上，不再开在第 1 分量上；多证一句 context 非空 ⟹ `ctx_view` ≥ 1，即 `ReadRecvAck` 标签要的 `read_ctx` 不为 0 |
| `step_leader_read_index` | 同样多证一句 `ctx_view` ≥ 1，即 `LReadRequest` 新加的 `ctx != 0` |

B32（空 context 的读请求挡在门外）继续需要：空 context 的视图是 0，而 0 在 spec 里表示"不带读"。
原 `implementation/Raft` 的 ghost-log 样例（`ghost_log_exp.rs` / `ghost_log_support.rs`）里的 append 和应答补 `read_ctx: 0`。

## 7. diff-2 规则（A3 起生效）

- 插桩只加行：`git diff <A2 基线> -- src/ports/raftrs` 的每一个 `+` 行必须是
  `proof {`/`}`、`assert(`、`let ghost`、`Ghost(`、`#[verifier`、`requires`/`ensures`/
  `invariant` 块、或对 ghost-only 方法（open_recv/open_tick/send/close_seg）的调用；
  不允许 `-` 行。
- 状态写入保持 `self.field = v;` 原样，后跟 ghost push + 一次 lemma 调用
  （ghost_log_exp.rs 模板）。
- lint 脚本：`scripts/port_diff2_lint.py`（A6，2026-09-23），CI 的 Lint job 每次运行。它对
  `git diff 36c7b17c -- src/ports/raftrs`（A2 收口 = 插桩前的基线）的每个 `+` / `-` 行分类：
  ghost（`proof {}` 块、`assert`、`let ghost`、`Ghost(..)` 实参、`requires` / `ensures` / `invariant`
  子句、`spec fn` / `proof fn` 项、`#[verifier]` 属性、只改 ghost 状态的方法调用——按整个文件扫描
  区域判定，hunk 之外开的块也算）、结构行（`use`、括号）、命名返回值 `-> (r: T)`、加了 `Ghost(..)`
  实参的同一行；其余可执行行必须在同一行或上方几行带 `[port, T<n>]` 标签（§2 的变换类别），
  标签之后同缩进的整块随之登记；`-` 行必须配对到登记过的改写。端口自有文件（`coupling.rs`、
  `alpha.rs`、`compose_bridge.rs`、`shims.rs`、`mod.rs`）和两个手写替代模块（`eraftpb.rs` = T2、
  `errors.rs` = T8）不在此规则内。没有归类的行一律报出（退出码 1），不静默放行。
  `--stats` / `--breakdown` 给出 §10 的行数。建立时清点出 7 处漏标签的改写（结果命名 T9、
  `Bytes` T2、hasher T7），补了注释标签；现为 0。

## 8. 原版 CI 对拍（差分测试）

移植版与原版并排喂同一输入序列逐步对拍；两侧配置 = §3.3。

**做法**（2026-09-07，`scripts/bench/raftrs/diff.sh`，驾驭程序 `diff_common.rs` 与基准共用
两个编译根）：自带确定性 PRNG 按种子生成事件流——全局时钟 tick、随机批量投递、对全体节点跑
ready/持久化/advance、变长载荷提案、丢包、重复投递、限时分区（30–130 步）、随机 campaign。
每条发出与投递的消息按字段展开（类型、from/to、term、index、log_term、commit、commit_term、
reject、reject_hint、request_snapshot、快照索引、context 哈希、每条 entry 的
(index, term, 类型, 长度, 内容哈希)），每次 ready 打印 ss/hs/entries/committed/light 部分，
每 200 步打印全体节点 term/lead/role/vote/commit/applied/first/last。两侧痕迹文本必须**逐字节
相同**（`cmp`）。

**消除原版的非确定性**：raft-rs 唯一随机源是选举超时（`rand::random_range`），配置里把
`min_election_tick = max_election_tick − 1` 钉死，并按节点 id 错开（同一常数会让全体同时超时、
永远分票）；哈希遍历顺序由 §9.2 的 fxhash 回退对齐（此前 std SipHash 随机种子让广播顺序每次
不同，差分不可能逐字节相等）。

**结果**（A3 时）：n ∈ {3, 5} × 配置 {默认；pre_vote + check_quorum + max_size_per_msg=1024 +
max_inflight_msgs=4} × 20 种子 × 6000 步，**80/80 痕迹逐字节相同**（每份 1–2 万行）。
覆盖（n=5 配置 1 种子 1 的 4000 步样本）：14 次当选、pre-vote 请求 1361、vote 请求 186、
AppendEntries 1771、其中拒绝 697（带非零 hint 265，即真实日志冲突回退）、心跳 1827、
提交批 232 + light 58（末态 216 条已提交）、分区 30 次、丢包 75、重复 55、
ProposalDropped 279。

**未覆盖**（gate 路径，两侧配置关闭）：快照/压缩、ReadIndex、成员变更、leader transfer、
batch append、learner。它们在 §3 裁剪清单内、在端口里为 external_body，本节不构成对它们的
保真证据。A5 后重跑 32/32（8 种子 × 3000 步，两侧配置不变）。

**这证明了什么**：T1–T9 变换（含 §7.2 的三处性能改动）没有改变可观测行为——同一输入下发出的
每条消息、每次持久化的 hard state、每条提交条目与原版完全一致；也为 A3 插桩后的回归检查提供
了基线（插桩只加 ghost 行，痕迹必须继续相同）。

## 9. 性能对比（端口 vs 原版，2026-09-07）

**方法**：一份基准程序 `scripts/bench/raftrs/bench_common.rs` 编两次——原版走 cargo
（钉住的 raft-rs ad13f3d9，默认特性 = protobuf-codec，`Bytes` 载荷）、端口走
`verus --compile --no-verify -C opt-level=3`（ghost 全部擦除，只剩 exec 代码）。两边只有
prelude 模块的 `use` 不同（端口无 `DerefMut`，写 `raft_log` 经 `log_mut` 适配）。同一核心
（`taskset -c 8`），EPYC 7702P，各跑两轮取第二轮，两边都关闭 glibc 堆顶 trim（见下）。
四项：`RawNode::new`、单节点 leader `propose`（原版 criterion 套件同款载荷梯度）、
`RawNode::ready`（原版套件同款构造）、**3/5 节点进程内集群**（ready/持久化/advance 循环 +
内存网络投递，计 leader 提交条目）。`scripts/bench/raftrs/run.sh` 复现。

### 9.1 第一轮（A2 收口时的端口）与归因

| 基准（ns/次） | 原版 | 端口（A2 收口） |
|---|---|---|
| 集群 n=3, batch 1, 64 B | 5880 | 5850 |
| 集群 n=3, batch 16, 64 B | 3463 | 4045（**+17%**） |
| 集群 n=3, batch 16, 1 KiB | 3594 | 4286（+19%） |
| 集群 n=5, batch 16, 64 B | 6374 | 7876（+24%） |

callgrind（perf 被 `perf_event_paranoid` 禁用）给出指令数 31.2 亿 vs 40.5 亿，多出的部分：
- **SipHash 18%**：`RandomState::hash_one` 7.45 亿条指令。原版用 fxhash，T7 曾换成 std 哈希器。
- **`Message::default` 8.4%**：手写 Default 里 `Arc::new(Vec::new())`（改 `Bytes` 之前是
  `Vec::new()`，不分配，但每次克隆都 memcpy）每条消息分配再释放；`Arc::drop_slow` 3.5 亿。
  原版 `Bytes::new()` 是静态空值。整体 alloc/free 端口是原版 2.7 倍。
- majority `committed_index` 8.8%，大半是其中的哈希查找。

一个排除掉的假象：默认 glibc 下原版 16 KiB propose 要 14.5 µs（端口 2.25 µs），不是 raft 逻辑
差异——原版的分配模式触发 glibc 堆顶 trim 抖动（strace：brk 6353 次 vs 1441 次；缺页 265k
vs 72k，RSS 相同）。关掉 trim 后原版降到 1.66 µs。`run.sh` 因此对两边都关闭 trim。

### 9.2 三处局部改动（结构不动，均入账本）

1. **载荷引用计数**（eraftpb.rs，T2）：`Entry.data/context`、`Message.context`、`Snapshot.data`
   从 `Vec<u8>` 改为 `Bytes = Arc<Vec<u8>>`，与原版默认构建的 `bytes::Bytes` 同语义；空载荷共享
   一个静态 `Arc`（`empty_bytes()`，external_body，`ensures b@ == Seq::empty()`）。Verus 视图穿透
   `Arc`（`data@` 仍是 `Seq<u8>`），eraftpb 契约原样保留。
2. **哈希器回到 fxhash**（mod.rs/shims.rs，T7 回退）：`shims::fx` 里 20 行 FxHasher；
   `DefaultHashBuilder = FxBuildHasher`，构造点恢复原文 `with_capacity_and_hasher(..,
   DefaultHashBuilder::default())`。**新增受信项**：`axiom_fx_builds_valid_hashers`（vstd 对
   `RandomState` 同款公理：确定性哈希器满足 `builds_valid_hashers`），各模块 `broadcast use`；
   `with_capacity_and_hasher` 的 assume_specification（vstd 只给了 RandomState 版）。
3. **`debug_assert*` 影子宏按 std 语义加门** `cfg!(debug_assertions)`：验证在 opt-level 0 进行，
   验证器仍看到检查；优化构建里去掉，与原版 release 一致。可靠性检查：整个端口在
   `-C debug-assertions=off` 下同样验证通过，说明没有证明依赖这些检查。

### 9.3 第二轮结果（ns/次；括号为端口相对原版）

| 基准 | 原版 | 端口 |
|---|---|---|
| RawNode::new | 1826 | 1316（−28%） |
| RawNode::ready | 374 | 299（−20%） |
| propose 0 B / 512 B | 291 / 395 | 285 / 388 |
| propose 4 KiB / 16 KiB | 800 / 2009 | 818 / 1848 |
| 集群 n=3, batch 1, 64 B | 5913 | 4691（**−21%**） |
| 集群 n=3, batch 16, 64 B | 3483 | 2920（**−16%**） |
| 集群 n=3, batch 16, 1 KiB | 3628 | 3110（−14%） |
| 集群 n=5, batch 16, 64 B | 6386 | 5351（−16%） |

端口在集群路径上快 14–21%，其余持平。快出的部分来自端口本来就省的地方：slog 宏是纯 no-op
（原版 `Discard` 仍构造 record）、MemStorage 无 RwLock（T7）、`Message::default` 不再分配。
残余的记账开销（`iter_mut` 改键快照多一次小 Vec、majority 用 Vec 代替栈数组）量级几十纳秒，
不再值得动。A3 的插桩会引入自己的开销，届时以本节为基线重量。

### 9.4 吞吐与延迟（`BENCH_ONLY=tput scripts/bench/raftrs/run.sh`，2026-09-07，优化后端口）

进程内仿真：吞吐 = leader 每秒提交的条目数（每轮提 `batch` 条后把所有消息投递到静止）；
延迟 = 单条提案从 `propose` 到 leader 提交的完整往返（append → follower 持久化 → 响应 →
commit），纯 CPU 路径，不含网络与磁盘。

| 吞吐（提交/秒） | 原版 | 端口 |
|---|---|---|
| n=3, batch 1, 64 B | 154 k | 201 k（+30%） |
| n=3, batch 16, 64 B | 263 k | 340 k（+29%） |
| n=3, batch 64, 64 B | 296 k | 366 k（+24%） |
| n=3, batch 256, 64 B | 347 k | 422 k（+22%） |
| n=3, batch 16, 1 KiB | 212 k | 248 k（+17%） |
| n=5, batch 16, 64 B | 156 k | 190 k（+22%） |
| n=5, batch 64, 64 B | 169 k | 202 k（+19%） |

| 单条提交延迟 | 原版 p50 / p90 / p99 | 端口 p50 / p90 / p99 |
|---|---|---|
| n=3, 64 B | 5.85 / 5.94 / 7.31 µs | 4.59 / 4.64 / 5.54 µs |
| n=3, 1 KiB | 5.99 / 6.12 / 7.57 µs | 4.72 / 4.83 / 5.70 µs |
| n=5, 64 B | 10.40 / 10.55 / 16.02 µs | 8.08 / 8.15 / 11.56 µs |

### 9.5 A3 插桩后重量（`scripts/bench/raftrs/run.sh`，2026-09-08，第二轮取值；ns/次）

| 基准 | 原版 | A2 端口（§9.3） | A3 端口（插桩后） |
|---|---|---|---|
| RawNode::new | 1807 | 1316 | 1289 |
| RawNode::ready | 387 | 299 | 338 |
| propose 0 B / 512 B | 297 / 406 | 285 / 388 | 296 / 367 |
| propose 4 KiB / 16 KiB | 777 / 1690 | 818 / 1848 | 792 / 1720 |
| 集群 n=3, batch 1, 64 B | 5940 | 4691 | 4545（−23%） |
| 集群 n=3, batch 16, 64 B | 3450 | 2920 | 2812（−18%） |
| 集群 n=3, batch 16, 1 KiB | 3574 | 3110 | 2993（−16%） |
| 集群 n=5, batch 16, 64 B | 6335 | 5351 | 5141（−19%） |

插桩（ghost 字段、ghost 操作、ghost 参数）全部在编译期擦除，集群路径与 A2 端口持平
（差异在 ±4% 内，是编译/取样噪声，非系统性变化），相对原版仍快 16–23%。A3 的几处 T3
改写（`record_vote` 的 contains+insert、`entries_opt`、store 早返回路径再调一次
`limit_size`、`send_append_aggressively` 的 loop 形式）没有可测的代价。零开销主张成立。

## 10. 负担实测（A6，2026-09-23）

回答"负担守恒"：ghost-log 方法把证明负担放在了哪里、各多少行、哪些是机械活。

### 10.1 各层行数（`wc -l`，含注释与空行）

| 层 | 文件 | 行数 | 性质 |
|---|---|---|---|
| 原子 spec | `protocol/Raft/{raft,raft_composite,raft_refinement,types,read_index}.rs` | 2,323 | 每个协议一份，与实现无关（A8 后；A6 时 1,827） |
| 安全证明 | `protocol/Raft/refinement_proof/*.rs` | 12,582 | 每个协议一份；换实现不重做（A8 加读安全定理 2,344 行） |
| 方法层 | `protocol/Raft/{ghost_log,ghost_log_compose}.rs` | 2,801 | ghost log 的定义、段、组合定理；换系统可复用（46 条引理是通用的） |
| 耦合层（端口自有） | `ports/raftrs/{coupling,alpha,compose_bridge}.rs` | 3,357 | 视图、E1、逐路径引理：**这是方法真正落到 raft-rs 上的部分** |
| raft-rs 模块（端口） | `ports/raftrs/` 其余 | ≈16,500 | 原版非测试代码 7,265 行（§2 探针）+ 移植与插桩 |

### 10.2 插到 raft-rs 里的行（diff-2，`port_diff2_lint.py --stats --breakdown`）

自 A2 基线（`36c7b17c`）起加进 raft-rs 各模块的行：

| 类别 | 行数 | 说明 |
|---|---|---|
| ghost 行 | 3,319 | 其中：**记录** 292（`ghost_set` / `ghost_send` / `open_*` / `close_seg` 调用、`Ghost(..)` 实参、`let ghost`）；**契约** 1,211（`requires` / `ensures` / 循环 `invariant`）；**证明** 1,298（`proof {}` 块、`assert`、引理调用） |
| 登记过的可执行改写 | 500 | 全带 `[port, T<n>]` 标签：`if let` + `get_mut` 改键检查、`iter_mut` 改键快照循环、结果命名、hasher、A8 的 `read_only.rs` 等 |
| 注释 / 空行 | 487 | |
| `eraftpb.rs` / `errors.rs` | 116 / 22 | 手写替代模块（T2 / T8），diff-1 的账 |

移植层（A1–A2，diff-1）的账在 §4–§5：逐字保留 91%。

### 10.3 机械与内核

把和 raft-rs 具体逻辑无关、换一个系统照样这么写的行算"机械"，需要读懂 raft-rs 才写得出的算"内核"：

| | 行数 | 内容 |
|---|---|---|
| 机械 | ≈4,580 | 记录行 292 + 耦合层里的视图定义与 ghost 写入器 1,487（`msg_view`、`state_view`、`ghost_set` 系、E1 的发射机器）+ 方法层 2,801 |
| 内核 | ≈4,820 | 端口契约 1,211 + 端口证明 1,797 + 耦合层的 67 条逐路径引理 1,815 |
| spec 侧 | 14,905 | 原子 spec 2,323 + 安全证明 12,582：每协议一次，与 raft-rs 无关 |

内核 4,820 行对应原版 7,265 行非测试代码，比例 0.66；加上机械部分 1.29（A6 收口时 0.48 / 1.05；A8 把读路径的证明加了进来）。spec 侧不摊进来：
它是"验证 Raft"的成本，不是"验证 raft-rs"的成本，换一个 Raft 实现照用。方法层的 2,653 行
同理。所以"负担守恒"的回答是：**每份实现要付的是耦合层 + 端口里的契约与证明，约等于原码
行数；spec 与安全证明是一次性的**。

### 10.4 验证时间与人时

- 全 crate（A8 后 1,970 项，pinned Verus 0.2026.08.02）单机 wall time 见下表；rolling 0.2026.09.21 相当。A6 收口时 1,871 项 / 136 s（user 540 s，7.4 GB）。
- 人时：raft-rs 这条线 A0–A7 的全部提交落在 8 个工作日（2026-09-06 至 09-09、09-22 至 09-23，63 次提交），
  由一名研究者与 AI 助手完成；没有更细的工时记录，不作更强的声称。

| 度量 | 值 |
|---|---|
| 全 crate 验证 wall time | 291 s（user 748 s，峰值内存 8.0 GB；AMD EPYC 7702P，Verus 并行验证；A8 的读路径引理与 `handle_read_ack` 是增量的大头） |
| 验证项数 | 1,970 |
| 自动 trigger 注记 | 0（CI 零门槛） |

## 11. 可运行宿主（A6，2026-09-23）

`scripts/bench/raftrs/host.rs` + `host_common.rs` + `host.sh`：每个节点一个进程，TCP 传输，
`host.sh [n] [秒] [配置]` 起 n 个进程跑指定秒数，每个节点把自己**已应用**的日志写成文件
（`index term 载荷`），脚本检查任意两份文件的公共前缀相同、每份从 1 起无缺口。

宿主只调用验证过的入口：`RawNode::new_gated`（空存储、门内配置）、`step_checked`（网络边界，
`valid_incoming` 在这里丢弃 `step_pre` 排除的消息）、`tick`、`propose`、`ready` /
`advance_checked` / `advance_apply`。它保证的是组合定理的四条环境假设（`composition.md` §3）：

1. 交给 `step_checked` 的每条消息都是某个对端从自己的 `Ready` 里发出、经 TCP 原样送达的
   （`causal`：只投递真包）；编码是自写的定长字段序列（`encode` / `decode`），快照不会上线（门外）。
2. 每个 `Ready` 先持久化——hard state，再 entries——**然后**才发它的消息（B23：投票消息在其
   `Ready` 稳定之后才发）。`advance_checked` 在 exec 里检查这一点，违反返回 `PersistContractViolated`。
3. 提交条目按序应用，每个 `Ready` 之后 `advance_apply`，apply 游标留在 `[applied, committed]` 内。
4. 配置静态且各节点相同。

**结果**（5 节点、20 秒、配置 1 = pre_vote + check_quorum + 1 KiB 消息，每节点每 20 ms 一条提议）：
5 个节点各应用 4,836 条，五份日志逐字节相同、无缺口；leader 收 43,337 条消息，follower 各约 9,900 条。

**仍是假设的**：TCP 的可靠有序投递是 `causal` 的实现（组合定理不要求有序，只要求"曾发过"）；
存储是 `MemStorage`（进程内），"持久化"是对存储 trait 的调用，存储实现本身在信任基里
（`coupling.md` §7）；五个进程在同一台机器上，没有跨机部署。这些不改变证书的内容，
只是宿主这一层的现状。
