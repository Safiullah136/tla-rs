# ghost-log 精化：文档地图与编号总表

> 目录重构于 2026-09-22。此前散在 16 个文件里的三套编号（阶段 A1–A4、里程碑 M1–M4、
> 条目 0/0b/0b-0/0b-1）合并成一条 A 线；记录性内容（已完成的检查清单、逐日进度）删去，
> 结论保留。历史版本在 git 里。

## 1. 文档地图

| 目录 | 文件 | 内容 | 读者 |
|---|---|---|---|
| `method/` | `method/design.md` | ghost-log 方法本身：动机、log 与 spec 的形式对应、接口契约、买到什么、能声称什么、边界 | 先读 |
| | `method/failure-patterns.md` | 直接精化为什么失败：八类 pattern、三种原料（history / prophecy / mover）、三个机器验证标本 | 论文 motivation |
| | `method/related-work.md` | 先行工作地图与净 novelty 陈述 | 论文 |
| `spec/` | `spec/raft-spec.md` | 原子 Raft spec：与 raft.tla 的逐动作对表、建模选择、三轮硬化史、安全证明架构、缺口 | 读证明前 |
| `raftrs/` | `raftrs/roadmap.md` | raft-rs 这条线：主张、A0–A10 进度与排期、剩余阶段的技术要点、非目标 | 看"下一步" |
| | `raftrs/port-audit.md` | 移植账本：纪律、允许变换 T1–T9、配置门、diff-1 逐条账、A2 契约、A5 契约账、差分测试、基准 | 查"改了什么" |
| | `raftrs/coupling.md` | A3 的耦合设计：字段对表与视图 V1–V3、消息汇率与 E1、逐路径落点、边界条件 B1–B35（§5）、使用约定与信任基（§7：调用方满足什么，证明才成立） | 读证明时；用 port 版代码前读 §7 |
| | `raftrs/composition.md` | A4 组合定理：rank 索引空间、路由、`theorem_compose`、假设清单 | 读证明时 |
| | `raftrs/findings.md` | 验证器标出并在上游见证的 raft-rs 缺陷（英文，可外发） | 对外 |
| `case-studies/` | `case-studies/slate.md` | 四个 case study 的名单与理由 | |
| | `case-studies/spec-sourcing.md` | spec 从哪来：路线 A（自证）与路线 B（接作者的模型检查过的 TLA+） | |
| | `case-studies/survey-specula-rust.md`、`case-studies/survey/`（含 `rust-raft-impls.md`：找 bug 用的不成熟 Rust Raft 实现） | Specula 表内 12 个 Rust 系统与候选的逐系统调研 | 查证据 |

代码里的对应物：方法层 `src/protocol/Raft/ghost_log.rs`、`ghost_log_compose.rs`；spec
`src/protocol/Raft/raft.rs`（+ `raft_composite.rs`、`raft_refinement.rs`）；安全证明
`src/protocol/Raft/refinement_proof/`；端口 `src/ports/raftrs/`（耦合层 `coupling.rs`、
桥 `compose_bridge.rs`、α 视图 `alpha.rs`）；见证测试 `scripts/bench/raftrs/origbench/tests/`。

**阅读顺序**（想看整个证明的结构）：`method/design.md` §2–§3 → `spec/raft-spec.md` §1 →
`raftrs/coupling.md` §1–§4 → `raftrs/composition.md` → 代码 `coupling.rs` 的 `inv` 与
`ghost_log_compose.rs` 的 `theorem_compose`。

## 2. 唯一的阶段编号：A 线

raft-rs 这条线的全部工作按时间排成一条 A 线。旧编号（Phase 0、A0.5、M1–M4、0/0b/0b-0/0b-1）
不再使用；代码注释里的旧标签按下表读。

| 编号 | 内容 | 状态 | 记录在 |
|---|---|---|---|
| A0 | spec 硬化三轮：照 raft.tla 补洞、按 raft-rs 闭合性补动作、截断与旧 term 复制、安全证明重建 | 完成 2026-09-08 | `spec/raft-spec.md` §3–§4 |
| A1 | 移植：raft-rs 在 crate 内编译，逐字保留 98% | 完成 2026-09-07 | `raftrs/port-audit.md` §1–§4 |
| A2 | 进 `verus!`，清 exec 层义务（溢出、越界、unwrap），不证 refinement | 完成 2026-09-07 | `raftrs/port-audit.md` §5 |
| A3 | 插桩与耦合：ghost log 埋进代码，17 个动作全部闭合 | 完成 2026-09-08 | `raftrs/coupling.md` |
| A4 | 组合定理：N 份节点证书 + 因果调度 ⇒ 分布式安全性 | 完成 2026-09-08 | `raftrs/composition.md` |
| A5 | panic-freedom（`abort` 带 `requires false`）+ 验证器标出站点的见证测试 | 完成 2026-09-22 | `raftrs/port-audit.md` §6、`raftrs/findings.md` |
| A6 | 可运行宿主（五进程 TCP）+ diff-2 lint（CI）+ 账本定稿 + 负担实测 | 完成 2026-09-23 | `raftrs/port-audit.md` §7、§10、§11 |
| A7 | 便宜的门外扩展：门外消息放宽、pre-vote + priority、group commit、转发 / transfer / check_quorum、batching | 完成 2026-09-22（`batch_append` / `skip_bcast_commit` 留门外） | 同上；账 `raftrs/port-audit.md` §6.1–§6.5 |
| A8 | ReadIndex（Safe 模式，强的一档：spec 加读动作，证线性一致读 `ReadsLinearizable`；`read_only.rs` 进验证区） | 完成 2026-09-23（lease read 永久出界） | 同上；账 `raftrs/port-audit.md` §6.6，定理 `spec/raft-spec.md` §4 |
| A9 | 成员变更 + learner（动地基：rank 索引空间、c_bound） | 待做 | 同上 |
| A10 | 快照 / 压缩 + request_snapshot（依赖 A9） | 待做 | 同上 |

代码标签对照：`[A2 R1]` = A2 期间"函数体暂未验证"的标记，`R2c` = A2 的第三批记录（ReadIndex
条目前置由此得名）；`[A3]`、`[A4 …]` 即 A3、A4；`[0b-0 …]` 与 `[0b-1 …]` 即 A5。这些标签留在代码里，
不改。

## 3. 其他编号（各自一个体系，互不重叠）

| 体系 | 含义 | 出处 |
|---|---|---|
| B1–B30 | 信任边界条件：代码与 spec 不对齐、靠假设或视图选择处理的点。常引：B1 拒票守卫放宽为 `true`；B6 单条 entry（A7-5 已退役）；B7 受信 abort（A5 已撤销）；B12 wire 消息带任期；B20 建模消息来自已配置 voter；B22 心跳 commit 不越界；B23 胜选时日志已持久化；B24 同意的 pre-vote 应答 commit 0/0；B25 raft-rs #511（term 0 拒 pre-vote）；B26 高任期 PreVote 的 commit-by-vote；B27 `assign_commit_groups` 的 `group_id > 0`；B28 transfer 消息任期不高于本节点；B29 转发的 TransferLeader 只到达指名的 leader；B30 `batch_append` 留门外；B31 读 context 一任期一次（调用方前置）；B32 读 context 非空；B33 LeaseBased 读出界 | `raftrs/coupling.md` §5 |
| T1–T9 | 移植允许的变换类别（T3 等价重写、T4 单态化/Deref、T5 去 unsafe、T9 零星改写） | `raftrs/port-audit.md` §2 |
| E1 | 发射规则：队列里每条**建模类型**的 wire 消息的每个分量在 ghost log 里有对应 Send，内容等于当时状态的视图；非建模类型是零语义消息，在证书外（A7-1）；k 条 entry 的 append 是 k 个分量（A7-5 BR1） | `raftrs/coupling.md` §2 |
| V1–V4 | 视图约定：votes_granted 角色冻结、match_index leader 冻结、next_index ghost 影子、（A8）`ReadOnly` 队列 ↦ `pending_reads`、`served_ctxs` ghost 影子 | `raftrs/coupling.md` §1 |
| H1–H8 | A0 第三轮硬化挖出的八项 raft-rs 行为 | `spec/raft-spec.md` §3 |
| BR1–BR3 | batching 的三条方法层规则：捆包视图、ghost 分解、修改即重发（旧名 R1–R3，因与 A2 记录号撞名改为 BR） | `raftrs/roadmap.md` §3 |
| diff-1 / diff-2 | 移植差（原码 → 可编译版）/ 插桩差（只加行） | `raftrs/port-audit.md` |
| ③a / ③b / ③c | 接口契约第三条的三档保证：静态分析 / 运行时断言 / Verus 证明。本项目只做 ③c，前两档是方法论上的降档通道 | `method/design.md` §4 |
