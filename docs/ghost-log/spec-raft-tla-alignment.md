# 原子 Raft spec 与 raft.tla 的对表清单

> Phase 0 验收文档，2026-09-06
> 对象：`src/protocol/Raft/raft.rs`（动作谓词）+ `raft_refinement.rs::LNextAtomic`
> （12 分支精化目标）。锚点：Ongaro 的 raft.tla 与 Raft 论文 §5。

## 1. Phase 0 硬化（本次补齐的三个洞）

| # | raft.tla 条目 | 我们的落点 | 说明 |
|---|---|---|---|
| 1 | RequestVote 的 UpToDate 检查（5.4.1） | `log_up_to_date` guard，挂在 LNextAtomic 的 GrantVote 分支 | 此前仅 composite 层有 |
| 2 | AppendEntries 的 prev-log 一致性（5.3） | `prev_log_ok` + `append_pos_ok`，挂在 FollowerAppendEntries 分支 | 同上 |
| 3 | AppendEntriesResponse success=FALSE | 新原子动作 `LRejectAppendEntries`（第 12 分支）：状态不变，发失败响应 | 此前拒绝发送只存在于 composite 层，impl 静默丢弃 |

**架构注记（guard 挂在哪一层）**：guard 附着在 **LNextAtomic 的析取分支**上而非
效果谓词体内。语义等价于谓词级硬化（精化目标携带全部 guard）；这样选是因为
transpiler 生成码（raft_gen.rs）的 ensures 直接引用效果谓词——生成码按 provenance
规则不可手改，而其 requires 未携带 prev-log 条件（CGrantVote 的 requires 恰好已带
up-to-date，CFollowerAppendEntries 未带）。挂在精化目标层使生成码与 12k 行
refinement_proof 零触碰。将来 transpiler 管线重生成时可将 guard 下沉回谓词体。

**Impl 侧同步（ghost_log_exp.rs）**：handle_request_vote 增加 up-to-date 检查
（不合格者不投票；已闭合 StepDown 的路径不回滚——回滚已结账的段会破坏耦合，
这是硬化过程中验证器抓出的真实教训）；handle_append_entries 的三条拒绝路径
各闭合一个 LRejectAppendEntries（发失败响应，替代静默丢弃）；接受路径在变异前
捕获 prev-log/位置 guard。新增 `demo_certificate` 签发点（定理实例化）。

## 2. 已建模且与 raft.tla 一致的部分

选主（Timeout/GrantVote/ReceiveVoteGranted/BecomeLeader/StepDown）、
日志复制（ClientRequest/SendAppendEntries/FollowerAppendEntries/Reject/
HandleAppendResponse/HandleAppendReject）、提交推进（AdvanceCommitIndex，
含 quorum 复制 guard 与 leader-only-commits-own-term guard）。

## 3. 有意的建模选择（与 raft.tla 的受控偏差，各有理由）

| 选择 | raft.tla | 我们 | 理由 |
|---|---|---|---|
| AppendEntries 载荷 | 一批 entries | 单条（has_entry: bool） | 简化标本；raft-rs 阶段经 1-to-N 视图或 spec 微调解决（探针决定待 Phase 3 现场裁） |
| 日志冲突处理 | 截断+覆盖 | 无截断，仅尾部追加（append_pos_ok 强制） | 无截断简化下的 LogMatching 保障；截断属 snapshot 期（扩展第 2 期）一并考虑 |
| 拒绝响应的 match_index | m_matchIndex = 0 | 0 | 一致 |
| 拒绝时的 term 更新 | UpdateTerm 独立动作先行 | StepDown 独立动作；impl 在拒绝路径不先 step down（响应带旧 term） | 两者皆为合法原子分解；与 raft-rs 行为的差异（raft-rs 先升 term 再拒）记录在案，raft-rs 阶段对齐 |
| 网络模型 | 消息集合（可丢/可重） | sent_packets 序列按段计 | log 层的 sends_between 语义；raft-rs 阶段发射耦合于 msgs 入队处 |
| 成员变更/快照/ReadIndex/PreVote | raft.tla 扩展版本有 | 未建模（feature gate） | 分期扩展第 1–3 期；成员变更模型在 upstream tla-rs 现成 |

## 4. 验证状态

硬化后全 crate 门：**1,256 项验证，0 错误，0 auto-trigger 注记**（钉住版
0.2026.08.02）。oracle 引理（composite→atomic）零修改通过——guard 事实
本就在 composite 的分支条件里。
