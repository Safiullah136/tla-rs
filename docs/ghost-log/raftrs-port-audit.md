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

每条 §4 记录必须引用一个 T 编号。

## 3. 裁剪清单与配置门（首投范围：选主 + 复制 + 提交）

### 3.1 文件级 gate（不移植）

| raft-rs 文件 | 行数 | 理由 |
|---|---|---|
| `confchange/{changer,restore}.rs`, `confchange.rs` | 472 | 成员变更 → 扩展第 1 期（upstream tla-rs 模型现成） |
| `read_only.rs` | 136 | ReadIndex / lease 读 → 扩展第 3 期 |
| `*/datadriven_test.rs` | 406 | 测试 harness |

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
| `max_inflight_msgs` | 保留默认 | 流控是 bookkeeping，spec 允许（LSendAppendEntriesAdvance） |

（本表由 `spec-raft-tla-alignment.md` §4.4 迁入，该处保留指针。）

## 4. diff-1 分类账（每处变换一行；A1 填写）

格式：`模块 | 原行号 | T 类 | 变换 | 备注`。`scripts/port_diff.sh` 的
added/removed 数须能被本表逐条解释。

| 模块 | 原行 | T | 变换 | 备注 |
|---|---|---|---|---|
| （空） | | | | |

### 4.1 模块进度

| 模块 | 原行数 | 状态 | 逐字保留 | 备注 |
|---|---|---|---|---|
| eraftpb.rs | (raft-proto) | 骨架 | n/a | 自有结构，无原文对应 |
| errors.rs | 174 | 骨架 | | |
| config.rs | 218 | 骨架 | | |
| util.rs | 178 | 骨架 | | |
| status.rs | 53 | 骨架 | | |
| storage.rs | 812 | 骨架 | | PortStorage |
| log_unstable.rs | 556 | 骨架 | | |
| raft_log.rs | 1904 | 骨架 | | A2 义务大户（116 unwrap） |
| quorum.rs + joint.rs + majority.rs | 74+98+255 | 骨架 | | T5/T6 落点 |
| tracker.rs + progress/inflights/state | 388+411+426+40 | 骨架 | | |
| raft.rs | 2966 | 骨架 | | 协议主体 |
| raw_node.rs | 840 | 骨架 | | Ready 组装 |

A1 验收：全部模块"编译通过"，本表逐字保留列有数，§4 账目覆盖全部 removed 行。

## 5. diff-2 规则（Phase 2 起生效）

- 插桩只加行：`git diff <A2 基线> -- src/ports/raftrs` 的每一个 `+` 行必须是
  `proof {`/`}`、`assert(`、`let ghost`、`Ghost(`、`#[verifier`、`requires`/`ensures`/
  `invariant` 块、或对 ghost-only 方法（open_recv/open_tick/send/close_seg）的调用；
  不允许 `-` 行。
- 状态写入保持 `self.field = v;` 原样，后跟 ghost push + 一次 lemma 调用
  （ghost_log_exp.rs 模板）。
- lint 脚本（follow-up）：按上述白名单检查 `+` 行。

## 6. 原版 CI 对拍（差分测试，Phase 3）

移植版与原版并排喂同一输入序列逐步对拍；两侧配置 = §3.3。记录在此。
