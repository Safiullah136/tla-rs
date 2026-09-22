# 编号与缩写总表（ghost-log / raft-rs 线）

各文档里的编号来自不同体系，这里统一列出。新文档起编号前先查这张表，避免撞名（A2 的记录号
R1/R2c 与 batching 的规则 R1–R3 已经撞过一次）。

## 阶段：A0.5 / A1 / A2 / A3 / A4（roadmap §1–§4）

| 编号 | 含义 | 状态 |
|---|---|---|
| Phase 0 | spec hardening，照 raft.tla 补原子 spec 的洞 | 完成 |
| A0.5 | 闭合性对表（第二轮 hardening），A3 的前置；产出 B 列表 | 完成 |
| A1 | 移植：raft-rs 在 crate 内编译，91% 逐字 | 完成 2026-09-07 |
| A2 | 进 `verus!`，清 exec 层义务（溢出、越界、unwrap），不证 refinement | 完成 |
| A3 | 插桩与耦合：ghost log 埋进代码，每段闭合到一个 spec 动作 | 完成 |
| A4 | 组合定理：N 份节点证书 + 因果调度 ⇒ 分布式模型合法行为 ⇒ 安全性 | 完成 2026-09-08 |

A2 内部的记录号：`[A2 R1]` = 函数体暂未验证（`external_body`）；`R2c` = ReadIndex 需带条目的前置。
**与下面的 R1–R3 无关。**

## 里程碑：M1–M4（roadmap §4.5）

| 编号 | 含义 |
|---|---|
| M1 | 首投证据线：0b-0 panic-freedom（完成）、自我移除探针（跳过）、0b-1 见证（完成）、可运行宿主、账本定稿 |
| M2 | 便宜且独立的扩展 + 找 bug：pre-vote + priority、group commit、转发/transfer/check_quorum、batching |
| M3 | 扩 spec 不动地基：ReadIndex |
| M4 | 动地基：成员变更 + learner，然后快照 |

## roadmap §5 的条目号：0 / 0b / 0b-0 / 0b-1

| 编号 | 含义 |
|---|---|
| 0 | batching（B6 / `batch_append`）放开 |
| 0b | 扩 gate 到 tikv 自有逻辑（prove-or-find） |
| 0b-0 | panic-freedom：`shims::abort` 带 `requires false` |
| 0b-1 | 给验证器标出的站点写见证测试（原版 raft-rs 上） |

## 方法层规则

| 编号 | 含义 | 出处 |
|---|---|---|
| E1 | wire 一致性：队列里每条消息在 ghost log 里有对应 Send，内容等于当时状态的视图 | A3 |
| R1 | 捆包视图：一条 wire 消息 ↔ k 条语义消息（k = 0 允许） | batching，§5 第 0 项 |
| R2 | ghost 分解：一次 exec 写 ↔ k 个 spec 动作，中间视图纯 ghost，只在出口对账 | 同上 |
| R3 | 修改即重发：`try_batching` 改写已入队消息时按当前状态重记 Send | 同上 |
| swap / mover | 写交错且中间有可观察点时，挪 ghost 条目并证明可交换；batching 不需要 | 方法文档 |

## B1–B23：信任边界条件（closability-preaudit §5 的表）

每条是"代码与 spec 不对齐、靠假设或视图选择处理"的一点。常引用的：B1 拒票守卫放宽为 `true`；
B6 单条 entry；B7 受信 abort（0b-0 已撤销）；B12 wire 消息带任期；B20 建模消息来自已配置 voter；
B22 心跳 commit 不越界；B23 胜选时日志已持久化。

## 移植账本

| 编号 | 含义 |
|---|---|
| T1–T9 | 允许的移植变换类别（port-audit §2）：T3 等价重写、T5 切片改 Vec、T9 派生改手写等 |
| diff-1 | 端口对原版的逐处变换账本（port-audit §4） |
| diff-2 | A2 之后"只加行"的规则（port-audit §5） |
| §3.3 配置门表 | gate 的配置取值，也是覆盖率进度条 |

## 文档地图

- `stage2-raftrs-roadmap.md`：计划与排序（§4.5 权威顺序）
- `raftrs-port-audit.md`：移植账本、A2 进度、0b-0 结账（§4.5）
- `raftrs-closability-preaudit.md`：B 列表
- `raftrs-composition.md`：A4 组合定理
- `raftrs-findings.md`：对外的 bug 记录（英文）
- `case-study-slate.md` / `spec-sourcing-and-proof-tiers.md`：case study 名单与路线
