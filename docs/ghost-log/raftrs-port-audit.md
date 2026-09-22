# raft-rs 移植审计（diff-1 分类账 + diff-2 纯加行账）

> 阶段 2 A1 起建，2026-09-07。对象：tikv/raft-rs @
> `ad13f3d90780f53aea2488c6a4b76c0d334bf136`（v0.7.0-29-gad13f3d，2026-05-13），
> 钉在 `third_party/raft-rs.lock`；`scripts/fetch_raftrs.sh` 取回参考副本，
> `scripts/port_diff.sh` 逐模块量化本账本的每一条。
> 前情：`raftrs-verus-compat-probe.md`（探针，三个前置设计决定已裁决）、
> `stage2-raftrs-roadmap.md` §2（A1/A2 验收）。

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
   镜像 `raft-rs/src/`），公开 API 同名同形，为 tikv drop-in 保兼容（roadmap §5）。
5. **gate 用配置或退化常量，不用改码**（§3）。被 gate 的路径若与保留路径缠绕，
   钉退化常量使其成为死分支，代码保留原样。
6. **payload 不透明**：entry data 存 `Vec<u8>` 透传，协议层不解释。
7. **许可与署名**：raft-rs 为 Apache-2.0（etcd 血统）。每个移植文件保留原版
   版权头，`//!` 移植头放在其后；本仓库 LICENSE 侧的 NOTICE 在 A1 收尾时补。

## 2. 允许变换清单（diff-1 类别，来自探针 §2，含实测量）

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
| prevote：`become_pre_candidate`、`MsgRequestPreVote*` | `Config.pre_vote = false` | 差分测试时原版同配置 |
| check_quorum / lease：`tick_heartbeat` 的 quorum 检查、`MsgCheckQuorum` | `Config.check_quorum = false` | 时钟类行为出界（roadmap §6） |
| ReadIndex：`step` 中 `MsgReadIndex*`、`handle_ready_read_index` | 依赖 read_only.rs，随文件 gate 出场 | |
| leader transfer：`handle_transfer_leader`、`MsgTransferLeader`、`MsgTimeoutNow` | 未建模 | 分支保留为不可达（宿主不发） |
| learner / priority：`Progress.is_learner`、`Config.priority` | learners 恒空；priority = 0 | |
| group commit：`use_group_commit`、`committed_index` 的 group 分支 | `enable_group_commit(false)` | tikv 扩展，spec 未建模 |
| 批量 entries：`prepare_send_entries` 一次多条 | `Config.max_size_per_msg = 0`（单 entry/消息） | spec 单条载荷一一对应（对齐文档 §4.1 #3） |
| 提议转发：`disable_proposal_forwarding` | = true | follower 不转发 propose |
| batch_append / skip_bcast_commit | 默认 false | 保持一条 AE 一条响应 |

### 3.3 配置门总表（差分测试两侧同配置）

| 配置 | 值 | 理由 |
|---|---|---|
| `max_size_per_msg` | 0 | 单 entry/消息，AE 与 spec 单条载荷一一对应；spec 批量化留扩展期 |
| `pre_vote` | false | 首投不建模 prevote |
| `check_quorum` | false | lease/时钟类行为出界 |
| `read_only_option` | Safe（路径不可达） | ReadIndex gate |
| `batch_append` | false | 一条 AE 一条响应 |
| `skip_bcast_commit` | false | |
| `priority` | 0 | |
| `disable_proposal_forwarding` | true | |
| `max_inflight_msgs` | 保留默认 | 流控是 bookkeeping；next_index 是 ghost 影子，spec 不约束发送时的推进 |

（本表由 `spec-raft-tla-alignment.md` §4.4 迁入，该处保留指针。）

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

**A3 入口（2026-09-08，信任基最小化，`raftrs-closability-preaudit.md` §7）**：port 自有的
验证过的入口，原函数原样保留。`raft.rs`：`valid_incoming`（`ensures r ==> step_pre(m)`）、
`step_checked`、自由函数 `append_msg_ok`；`step_pre` 增三条网络边界条件（B4 成功响应
`index <= last_index`、B6 `entries.len() <= 1`、B10 `index > 0 ==> log_term > 0`）；`Raft::new`
的受信契约补记空存储起始状态。`raw_node.rs`：`config_in_gate`/`new_gated`、`gated_msg_type`/
`step_checked`、`persist_records_check`/`advance_checked`，`persist_contract` 拆为
`persist_records_ok` + `persist_storage_ok`。`storage.rs`：trait 增 `spec fn spec_hard_state`，
`initial_state` ensures 绑定它；`MemStorage::initial_state` 的 `clone()` 改逐字段（T3）。
`errors.rs`：新增 `StepInvalid`/`StepOutsideGate`/`ConfigOutsideGate`/`StoreNotEmpty`/
`PersistContractViolated`（T9，Display/PartialEq 同步）。

**A4 入口（2026-09-08，`raftrs-closability-preaudit.md` §6.1 / `raftrs-composition.md`）**：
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

## 4.3 A2 进度（模块进入 verus! 验证区）

A2 = 逐模块进入 `verus!`，清 exec 义务（溢出/越界/unwrap/panic），零协议 ghost。
关键机制决定（2026-09-07，均有探针依据）：

- **Verus 接受 trait 泛型和 Deref 读**：`T: Storage` 泛型保留；`Raft<T>` 经 Deref
  读 RaftCore 字段的 388 处原样保留；只有 DerefMut 写不可建模，去掉
  `impl DerefMut`（T4-a）后由 rustc 精确报出 73 个写入点，改为 `self.r.x`
  （T4-b，`scripts/port_deref_writes.py`）。探针原计划的整体单态化和 Deref 摊平
  **不做**。
- **panic 家族**：`shims::abort(msg) -> !`（external_body，无 requires）；
  `fatal!/assert!/assert_eq!/debug_assert*/unreachable!/panic!` 在 mod.rs 文本作用域
  影子定义为调用它。运行时语义不变（进程终止），证明"不可达"是 A3 的事。
- **vstd 缺口用 shim 补规约**（`shims.rs` verus! 块）：`Vec::capacity`（assume_spec，
  `len <= r`）、`HashMap::get_mut`（按 vstd `vec_index_mut` 的 `final()` 形式建模，
  就地修改可精确推理）、`keys_of/set_to_vec`（external_body，键快照）、
  `sort_u64_asc/sort_index_desc`（T6，external_body + 排序/多重集合同契约）、
  `cmp::min/max`（带契约的 exec 函数）。
- **Verus 子集实测不支持**（T3 改写点）：`iter().map/collect/enumerate`、
  `mem::take`、`cmp::min/max`、`is_ok_and/is_some_and`、`Option::map(闭包)`、
  `sort_*`、`to_vec/drain/retain`、`[a..]`/`[..b]` 切片（只有 `Range<usize>`）、
  for 循环里的 `continue`、for 头的元组模式、返回类型里的 `'_`、`Box<dyn A+B>`、
  `std::io::Error`、`String::len`、派生的 `Default`/`Clone`（external，须手写）、
  含私有字段的结构体在 open spec 里不可访问字段。
- **不变量风格**：type_invariant 走不通（vstd 的 Vec 变异方法未标 no_unwind），
  用显式 `wf()` requires/ensures 传递（ghost_log_exp 同款）。

| 模块 | 状态 | 义务处理要点 |
|---|---|---|
| eraftpb.rs | ✅ 验证区 | 手写 Default；take_*/mut_* external_body + ensures；compute_size external_body（原版同样不查溢出） |
| tracker/state.rs | ✅ | 手写 Default |
| tracker/inflights.rs | ✅ | 环形缓冲 `wf`（窗口在 buffer 内、cap ≤ usize::MAX/2）；`free_to` 循环不变量；`is_some_and`→match |
| tracker/progress.rs | ✅ | `wf` = ins.wf ∧ matched/pending_snapshot < u64::MAX；`+1` 站点前置条件 n < u64::MAX（**原版潜在溢出**） |
| quorum.rs / joint.rs / majority.rs | ✅ | T5 去 unsafe 栈数组（改 Vec，n≤7 多一次小分配，基准记账）；T6 排序 shim；闭包参数 `requires forall id. check.requires((id,))`；DerefMut 留块外 |
| util.rs | ✅ | limit_size 的 take_while 闭包改循环（`entries.len() ≤ u32::MAX` 前置）；Union::iter 物化为 Vec；entry_approximate_size 饱和加 |
| tracker.rs | ✅ | 字段放 pub（T9）；`iter_mut` 循环改键快照 + get_mut；`apply_conf`/`Configuration::new` 留块外（confchange 类型 / IntoIterator） |
| config.rs | ✅ | `validate` external_body + 校验结果作 ensures（消息用 format!）；`2 * election_tick` 前置条件 |
| errors.rs | ✅（枚举） | `Io`/`Other` 载荷改 String（io::Error / Box<dyn> 不在子集）；Display/From/PartialEq 留块外 |
| storage.rs | ✅ | **Storage trait 带 `spec fn wf/spec_first_index/spec_last_index` 和方法契约**；MemStorage 去 Arc/RwLock（T7，单线程）；`wl`/`mut_hard_state` 留块外；快照/压缩（gate）external_body；`append` 连续性证明 |
| log_unstable.rs | ✅ | `wf`：offset 连续、offset ≥ 1、有快照时 offset = 快照索引 + 1；entries_size 饱和运算（T9）；`&[k..]` 改索引循环 |
| raft_log.rs | ✅ | `wf` 组合 store/unstable 的 wf 与水位上界；`term(0)` 必为 0 的链条（find_conflict_by_term 的 `-= 1`）；`scan`（FnMut 回调）与 `all_entries`（无 measure 递归）留块外 |
| raft_log.rs（复查修正，2026-09-08） | ✅ | `maybe_commit` / `maybe_persist` 的 `is_ok_and` 改写曾把 `term()` / `store.term()` 提到 `&&` 之前无条件求值（多一次 storage 读，且 `term()` 对非 Compacted/Unavailable 的 storage 错误会 abort，原版在该分支不会触发）；改回嵌套 if，恢复原版短路顺序。差分测试 16/16 一致（seed 1,2,9,10 × n=3,5 × cfg 0,1）。`shims::rand` 的固定种子同日修正：首次调用时从 OS 熵播种（`RandomState`，std 自带），每个进程走不同序列；契约不变（值落在区间内），精化不受影响（`LTimeout` 无条件使能） |
| raft.rs | R2c ✅（非 gate 路径） | R1：整体进 verus!，102 个方法暂 external_body。R2a：`RaftCore::wf`/`Raft::wf`（日志与 tracker 的 wf、term < MAX、非 Follower ⟹ promotable）、`headroom`/`index_headroom`（选举/追加余量）、`step_pre(m)`（按消息类型的入参有效性，含 `append_msg_wf` 连续性）；摘掉 71 个 external_body（访问器、RaftCore 发送族、reset/become_*/campaign/hup/poll/tick*/maybe_commit/append_entry/commit_apply/on_persist_*/handle_append_entries/handle_heartbeat）。T3：`iter_mut` 循环→键快照 + `get_mut`（`lemma_wf_insert` 步进引理）、`campaign` 字节串标签→`CampaignType` 枚举（外部 `campaign(&[u8])` 包装保留签名）、`is_ok_and`/`try_from`/`skip_while` 改写、`poll↔campaign` 互递归标 `exec_allows_no_decreases_clause`；T5：`append_entry(&mut [Entry])`→`&mut Vec<Entry>`（元素写需 Vec）；T9：`Structural` derive（exec `==` 对规约可见）；`mut_prs` 回块内（`final()` 式规约）。R2b：`step`（分发器，`bytes_eq` 换字节串 `==`）、`step_candidate`/`step_follower`、`handle_append_response`/`handle_unreachable`、`maybe_send_append`（复制发送链）进验证区；为此 `Storage::entries`/`RaftLog::slice`/`RaftLog::entries` 增加「[low,high) 前缀、自 low 连续」的 ensures（`limit_size` 前缀 ensures，`Unstable::slice` 导出边界），`find_conflict_by_term` ensures `r.0 <= index`；`ProgressTracker::get_mut` 的契约内含 wf 保持（借用结束时自动恢复 wf，免去逐点引理）；`step_pre` 补 MsgAppendResponse 的 `index/reject_hint < MAX` 与 MsgHup/TimeoutNow 的 `m.term < MAX-1`。R2c：`step_leader`（提案循环——含 confchange 解析与 `confchange::joint`——逐字移入 gate 辅助函数 `check_conf_change_proposals`，external_body + 帧契约）、`handle_heartbeat_response`（`advance` 的 Vec 改索引循环；match-guard 借用改绑定局部变量）、`bcast_heartbeat`/`pending_read_count` 进验证区；`read_only.rs` 五个 gate 方法改为块内 external_body 签名；`Raft::new` 受信契约（`requires store.wf(), max_inflight ≤ MAX/2, applied < MAX ensures Ok ⟹ wf`，假设已注明）；`commit_apply` 的追加余量只在 `auto_leave && Leader`（joint gate）下要求。`has_unapplied_conf_changes`：`scan` 的 FnMut 回调按 raft_log.rs 预留的方式把分页循环写开（T3）。仍 external_body 24 个：全部为 gate 路径（快照 6、ReadIndex 1、confchange 3、group-commit 3、transfer 1、batch 1、inflight 内存调优 3）、`new`/`with_default_logger`、`mut_prs`/`mut_store`（`&mut` 字段返回的 final 式模型）、`campaign(&[u8])` 包装、`campaign_transfer_context`（字节串常量） |
| alpha.rs（端口自有） | A3 | `value_view`（uninterp）、`entry_view`、`ents_view`：具体条目到 spec `LLogEntry` 的读法 |
| raw_node.rs | ✅ | 全部进验证区（`new` 除外，受信契约同 `Raft::new`）。`RawNode::wf` = raft.wf ∧ commit_since_index < MAX；API 前置：`tick`/`campaign` 需 `headroom`、`propose` 需 `index_headroom`、`step(m)` 需 `raft.step_pre(m)`、`advance*` 需 `records` 非空（ready 之后调用——raft-rs 的使用契约）且 `!auto_leave`（joint gate）。T3：`mem::take`→`shims::take_vec`、`to_vec`→`slice_to_vec`、`drain(..)`/`while let front()` 改 pop_front 循环（vstd 无 `front/back` 规约，`back()` 改索引）、`unwrap_or_default`/`is_some_and` 改 match；T4-b：`let raft = &mut self.raft` 摊平为 `self.raft`；T9：Ready/ReadyRecord/LightReady 手写 Default，RawNode 字段 pub，SoftState/HardState `Structural`，Snapshot/SnapshotMetadata/ConfState 手写 Clone（值相等契约）；T3-LO：Ready 计数 `max_number += 1` 饱和 |
| status.rs | 块外 | 宿主只读视图（生命周期参数结构体），暂不进验证区 |
| read_only.rs | 类型进块 | ReadState/ReadIndexStatus/ReadOnly 三个类型（RaftCore 字段）+ 受信 `new`；方法永久 external（gate） |
| confchange | 永久 external（gate） | |

检查点：batch 1（2026-09-07）1489 项；batch 2 1545 项；raft_log 1583 项；R1 全模块进块 1589 项；R2a 1673 项；R2b 1679 项；R2c 1739 项；**A2 收口 1742 项**，0 错误 0 注记（A1 收口为 1256）。逐字保留 91%（`scripts/port_diff.sh`，2026-09-07 R2c；新增行几乎全是规约/证明）。

**A2 中发现的 raft-rs 潜在溢出**（均以前置条件或饱和运算处理并记账）：Progress 上的
`n + 1`（match/next 索引）、Inflights 的 `start + count`、Config 的
`2 * election_tick`、`persisted + max_apply_unpersisted_log_limit`、
`entries_size`/`uncommitted_size` 的累加、tick 计数器 `+= 1`。

R2a 新增（raft.rs）：
- `become_candidate` 的 `term + 1`、`become_leader`/`commit_apply` 追加空条目的
  `last_index + 1`、提案追加的 `last_index + 1 + n`：**前置条件** `headroom()` /
  `index_headroom()`，经 `campaign`/`hup`/`poll`/`tick`/`step_pre` 一路暴露到 API（2^64 次
  选举/条目后 raft-rs 会回绕；宿主 A3 在调用前检查，或接受"永不发生"的假设）。
- `step` 的入参有效性 `step_pre(m)`：`m.term < MAX`（高任期原样采纳）、MsgHup 需 promotable
  （raft-rs 对 learner 收 MsgHup 会一路走到 `get_mut(id).unwrap()` panic，**原版潜在 panic**）、
  MsgAppend 需 `append_msg_wf`（条目自 index+1 连续且不越界——`maybe_append` 的文档契约）。
- `load_state` 的 `hs.term < MAX`；`send_append(to)` 要求 `to` 在 progress 内（原版 unwrap panic）；
  `maybe_commit` 要求 Leader（同上，`get_mut(self_id).unwrap()`）。
- 饱和：`election_elapsed/heartbeat_elapsed += 1`、`UncommittedState` 的字节求和。
- `send_append_aggressively` 的 `while maybe_send_append {}` 与 `poll↔campaign` 互递归：
  不证终止（`exec_allows_no_decreases_clause`，记账）。
- R2c：`step_pre` 补 MsgReadIndex 需带一个条目（raft-rs 直接索引 `entries[0]`，**原版潜在 panic**）；
  `RawNode::advance*` 要求 `records` 非空（`commit_ready` 的 `back().unwrap()`，原版潜在 panic——
  即"advance 必须跟在 ready 之后"的使用契约）；`RawNode::new` 要求 `config.applied < MAX`
  （`commit_since_index` 的 `+1`）；`max_number += 1` 饱和。

### 4.4 这些"潜在 panic / 溢出"算不算 bug：可达性分类（2026-09-09）

A2 记账时把它们统一处理成前置条件或饱和运算，但**加一条前置条件不等于判定它是 bug**——那只是把
一条原本隐含的义务显式化。判定要问三个问题：入口是不是 public？违反它的输入能不能由网络或一次
合法 API 调用产生？项目自己有没有把这条义务写进文档？据此逐条分类（代码位置为本端口，逻辑与
上游逐字一致）：

| 站点 | 已核实的证据 | 判定 |
|---|---|---|
| `MsgReadIndex` 不带条目 → `m.entries[0]`（`raft.rs:3570`） | 代码自身注释写明 "MsgReadIndex is also forwarded to leader"，消息**来自网络**；上游 `step()` 是 public 且不做任何入参校验 | **最像真 bug**：畸形/截断消息可崩掉 leader。非拜占庭模型下，崩溃于网络输入通常仍算健壮性缺陷 |
| `maybe_commit` 的 `get_mut(self_id).unwrap()` | 站点确认存在；本端口靠 gate 不变量 `progress.dom() == voters ∧ voters ∋ self.id` 消掉 | **候选真 bug，与 Specula 发现 #3 成链**：leader 把自己移出配置后 Specula 证明它**不会 step down**，而此时 progress 已不含自己，下一条 AppendResponse 即命中该 unwrap。若成立，则 #3 的后果比其报告的"活性/心跳压制选举"更严重，是崩溃 |
| `become_leader` 的 `get_mut(id).unwrap().become_replicate()` | 站点确认存在 | 与上一条同源 |
| 非 voter 收 `MsgHup` | 确认 `hup()` **不检查** `promotable`，直接进 `campaign_kind`；本端口的 `requires promotable` 是我们自加的 | **待定**：链路形状对，但未验证出端到端复现（learner 在 `progress` 内，未必命中 unwrap） |
| `send_append(to)`，`to` 不在 progress | public 方法，义务未文档化 | API 契约缺陷，非安全问题 |
| `advance` 不跟在 `ready` 之后 → `back().unwrap()` | raft-rs 文档明确要求该调用顺序 | **不算 bug**：文档化的使用契约；Rust 库 misuse 触发 panic 属常规 |
| `n + 1`、`start + count`、`entries_size` / `uncommitted_size` 累加、tick 计数器 | 需 2^64 次选举或条目 | **不算**：理论可达、实际不可达 |
| `2 * election_tick` 溢出 | 用户配置，`Config::validate` 不查 | 边缘（需 `election_tick > usize::MAX/2`），配置校验缺失，价值低 |

两条必须写明的自我限定：

1. **表中数条是"在 gate 内被假设掉"，不是"被证明不可达"。** `maybe_commit` 最典型——我们的证明
   依赖 `voters ∋ self.id`，而成员变更被 gate 挡在门外，所以门内确实安全，门外是开放问题。这正是
   roadmap §5 的 0b（扩 gate 到 tikv 自有逻辑）与 0b-0（把 abort 变成证明义务）的意义：这些站点
   当前状态是**义务被假设**，不是**义务被证明**。
2. **上游 `step()` 没有任何入参校验，`valid_incoming` 是本端口自加的**（A3 信任基最小化，§4.0）。
   即第一条（ReadIndex）在**原版**里是敞开的，在本端口里被挡住了；对外表述时必须区分，不能让读者
   以为原版也有这层保护。

**待办（记入 roadmap §5 0b-1）**：把前两条写成复现测试。对 panic 而言复现很便宜（一个 `#[test]`
加 `catch_unwind`，Specula 的四个发现也都是这样复现的，没有一个来自 TLC）。测试写在**原版
raft-rs** 上，不动本端口。

### 4.5 0b-0 panic-freedom 结账（2026-09-22）

**做了什么。** `shims::abort`（`fatal!` / `panic!` / `assert!` 的唯一出口，原 B7 "受信 abort"）改为
`requires false`：每一处 abort 从此是一条证明义务，验证器必须证明它不可达，或者由我们写出它需要的前提。
全 crate（pinned 0.2026.08.02）**1833 verified / 0 errors**；端口内新增 `[0b-0]` 标注 136 行，全部是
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

**验证器标出的站点**（先由验证器说话，再判可达性；见证测试归 0b-1）：

| 站点 | 验证器给出的前提 | 判定 |
|---|---|---|
| **`RawNode::advance` 在 `config.applied > hard_state.commit` 启动后的第一次调用** | `RawNode::wf` 要 `commit_since_index <= committed`。**验证器在构造函数上标出（探针，2026-09-22）**：把 gate 的 `c.applied == 0` 放宽为 `< u64::MAX`，并把 `Raft::new` 的信任契约按函数体补精确（`c.applied > 0 ⟹ applied == c.applied`，因为 `commit_apply_internal(c.applied, true)` 跳过区间检查），验证 `raw_node` 模块得到且只得到一条错误：`raw_node.rs:616 assert(rn.commit_since_index <= rn.raft.r.raft_log.committed): assertion failed`（`applied <= commit_since_index` 那半边通过）。上游 `Raft::new` 注释自陈 "at initialize, it is possible that applied_index > committed_index"，`RawNode::new` 把 `commit_since_index` 设为 `config.applied`，第一次 `advance()` → `advance_apply_to(commit_since_index)` → `applied_to` 的 `fatal!` | **已见证**（0b-1，`scripts/bench/raftrs/origbench/tests/witness_0b1.rs`，上游 ad13f3d）：存储 3 条、hs.commit = 2、`config.applied = 3`，`new` → `ready` → `advance` 即 panic `applied(3) is out of range [prev_applied(3), committed(2)]`（raft_log.rs:329）。public API + `Config::validate` 通过的配置。定性：库自己承认的启动状态在下一步被自己的断言否定，属 API 契约自相矛盾；TiKV 走 `advance_append_async` + 自己的 `advance_apply_to`，未必命中，上报时按 raft-rs 库层面写 |
| `become_leader` 的 `last_index == persisted` | B23 | **不是 bug**：上游注释写明的宿主契约（`is_persisted_msg` 顺序）；违反它会 abort，属文档化 misuse |
| `ready()` 的 `assert_eq!(record.last_entry, None)` | 当选时无待持久化 record | 同族：用 `advance_append_async` 的宿主若在调用 `on_persist_ready` 之前放进投票响应，abort。文档只写在代码注释里，API 文档未提——可作 API 契约备注 |
| `handle_heartbeat` 的 `commit_to(m.commit > last)` | B22 | 与 R2c（ReadIndex 空条目）同类：**来自网络的畸形消息可崩掉 follower**，上游 `step()` 不校验；正确 leader 永不触发。可与 R2c 合并成一条"入网消息未校验"报告 |
| `advance_apply_to(idx)` 越界 | apply 游标 | 文档化的使用契约，不算 |
| `set_randomized_election_timeout` | 区间 | `#[doc(hidden)]` 测试接口，不算 |
| `send()` 的任期规则 | 门内全部证过 | #511 的路径（pre-vote、term 0）在 pre-vote 门外，M2 开门时验证器会重新标出 |

**0b-1 见证结果（2026-09-22）**（对外版本：`raftrs-findings.md`，英文，含影响与修法）：两处验证器标出的站点都在上游 raft-rs（ad13f3d，2026-05-13）上复现，
测试在 `scripts/bench/raftrs/origbench/tests/witness_0b1.rs`，`cargo test --release --test witness_0b1`：
(1) 上一表第一行，`applied(3) is out of range [prev_applied(3), committed(2)]`；(2) R2c：单节点当选并提交
本任期条目后，`step(MsgReadIndex)` 不带条目 → `raft.rs:2905` `index out of bounds: the len is 0`。
两条都是 public API 上、合法状态下的 abort。**措辞**："验证器标出 N 处、见证确认其中 M 处可达"——发现归验证器，
测试只是报告工件；可达性由人判加测试，不是验证器给的。`maybe_commit` 的 unwrap（与 Specula #3 成链）
不在此列：它要等成员变更进 gate 后由验证器在真实语义下标出（M4），自我移除探针已跳过（roadmap §4.5）。

**被证明不可达（门内）的 abort**，即不需要任何新对外假设：`maybe_append` 的 `conflict <= committed`、
`truncate_and_append` 越界、`find_conflict_by_term` 的 `None`、`has_unapplied_conf_changes` 的两处、
`become_candidate` 自 Leader、`vote_resp_msg_type`、`prepare_send_entries` 在 Snapshot 态或满窗、
`MsgTransferLeader` / `MsgReadIndex` 转发（门外类型）、`become_leader` 的空条目被拒、`stable_entries` /
`stable_snap` 不匹配（`persist_contract` 已含）、`next_entries` 的存储失败（存储同步）。

**自我限定。** (1) 存储同步、B23、ready/advance 配对、当选时无待持久化 record 都是宿主契约：本端口把它们写成 `RawNode` 入口的前置条件并在
`valid_incoming` 里可判定的部分做了判定，但 `RawNode::new` 仍 `external_body`，它的 `wf` 后置里
新加的 apply 游标子句是**信任**的——这恰是第一行那个候选的位置。(2) 对拍与基准不受影响：全部改动是契约，
无一行执行逻辑变化（diff-2 规则）。

## 5. diff-2 规则（Phase 2 起生效）

- 插桩只加行：`git diff <A2 基线> -- src/ports/raftrs` 的每一个 `+` 行必须是
  `proof {`/`}`、`assert(`、`let ghost`、`Ghost(`、`#[verifier`、`requires`/`ensures`/
  `invariant` 块、或对 ghost-only 方法（open_recv/open_tick/send/close_seg）的调用；
  不允许 `-` 行。
- 状态写入保持 `self.field = v;` 原样，后跟 ghost push + 一次 lemma 调用
  （ghost_log_exp.rs 模板）。
- lint 脚本（follow-up）：按上述白名单检查 `+` 行。

## 6. 原版 CI 对拍（差分测试）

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
永远分票）；哈希遍历顺序由 §7.2 的 fxhash 回退对齐（此前 std SipHash 随机种子让广播顺序每次
不同，差分不可能逐字节相等）。

**结果**：n ∈ {3, 5} × 配置 {默认；pre_vote + check_quorum + max_size_per_msg=1024 +
max_inflight_msgs=4} × 20 种子 × 6000 步，**80/80 痕迹逐字节相同**（每份 1–2 万行）。
覆盖（n=5 配置 1 种子 1 的 4000 步样本）：14 次当选、pre-vote 请求 1361、vote 请求 186、
AppendEntries 1771、其中拒绝 697（带非零 hint 265，即真实日志冲突回退）、心跳 1827、
提交批 232 + light 58（末态 216 条已提交）、分区 30 次、丢包 75、重复 55、
ProposalDropped 279。

**未覆盖**（gate 路径，两侧配置关闭）：快照/压缩、ReadIndex、成员变更、leader transfer、
batch append、learner。它们在 §3 裁剪清单内、在端口里为 external_body，本节不构成对它们的
保真证据。

**这证明了什么**：T1–T9 变换（含 §7.2 的三处性能改动）没有改变可观测行为——同一输入下发出的
每条消息、每次持久化的 hard state、每条提交条目与原版完全一致；也为 A3 插桩后的回归检查提供
了基线（插桩只加 ghost 行，痕迹必须继续相同）。

## 7. 性能对比（端口 vs 原版，2026-09-07）

**方法**：一份基准程序 `scripts/bench/raftrs/bench_common.rs` 编两次——原版走 cargo
（钉住的 raft-rs ad13f3d9，默认特性 = protobuf-codec，`Bytes` 载荷）、端口走
`verus --compile --no-verify -C opt-level=3`（ghost 全部擦除，只剩 exec 代码）。两边只有
prelude 模块的 `use` 不同（端口无 `DerefMut`，写 `raft_log` 经 `log_mut` 适配）。同一核心
（`taskset -c 8`），EPYC 7702P，各跑两轮取第二轮，两边都关闭 glibc 堆顶 trim（见下）。
四项：`RawNode::new`、单节点 leader `propose`（原版 criterion 套件同款载荷梯度）、
`RawNode::ready`（原版套件同款构造）、**3/5 节点进程内集群**（ready/持久化/advance 循环 +
内存网络投递，计 leader 提交条目）。`scripts/bench/raftrs/run.sh` 复现。

### 7.1 第一轮（A2 收口时的端口）与归因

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

### 7.2 三处局部改动（结构不动，均入账本）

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

### 7.3 第二轮结果（ns/次；括号为端口相对原版）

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

### 7.5 A3 插桩后重量（`scripts/bench/raftrs/run.sh`，2026-09-08，第二轮取值；ns/次）

| 基准 | 原版 | A2 端口（§7.3） | A3 端口（插桩后） |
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

### 7.4 吞吐与延迟（`BENCH_ONLY=tput scripts/bench/raftrs/run.sh`，2026-09-07，优化后端口）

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
