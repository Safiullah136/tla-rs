# 阶段 2 Roadmap：raft-rs 的 ghost-log 精化

> 规划文档，2026-09-06；执行排期见 §4.5（2026-09-22）
> 前情：阶段 1 已交付 log 层 + 入口定理（`ghost_log.rs`）、11/11 动作全覆盖标本
> （`ghost_log_exp.rs`）、三级形状标本（`examples/deposit{,_batch,_settle}/`）、
> 失效模式调研与 related work（本目录）。机制风险已全部预先清空；
> 本阶段是把机制推上真实实现（tikv/raft-rs），无未验证机制依赖。
> 范围决定（已定）：仅 Rust/Verus；自动化与多语言为 follow-up。

---

## 0. 主张与工件结构

**项目成功判据（用户裁定，2026-09-06）**：Verus 版 raft-rs **完整证明** + 与
raft-rs **性能同档** + **可 plugin 进 tikv**。运行时校验器（③b）不做（见 §6）。

近期（首投）主张，两件套：

```
③c: 【移植版】被证明精化社区 Raft spec 的核心片段     ← 全强度证明
桥:  移植保真审计(静态 diff 记账 + 动态差分测试)      ← 论证移植版与原版是同一个实现
```

终局主张（成功判据的兑现,依赖扩展第 1–3 期,见 §5）：功能覆盖达 tikv 所需后,
经适配壳替换 tikv 内的 raft-rs 并通过 tikv 级压测。

**移植 ≠ 重写**：结构、分解、调用图、语句顺序原样保留，仅在 Verus 子集拒收处做
语义等价的机械变换。两笔 diff 分开记账：

- **diff 1（移植差）**：原码 → 可编译版。零 ghost，逐类变换记录理由（允许变换清单）。
- **diff 2（插桩差）**：可编译版 → 插桩版。**纯加行**（加行不改行原则在此严格成立，
  lint 可查：每行都是 ghost/proof 行）。

**两刀减压（已定，写入 scope 声明）**：

1. **发送 = 入队**：观察边界定在 `r.msgs` 入队处；队列到网线归 spec 的异步网络模型。
   Ready 的发送推迟由此坍缩，闭合点回到库内。
2. **无崩溃范围**：11 动作 spec 无 crash 模型 ⟹ 持久化时机不可观察 ⟹ HardState
   落盘推迟不构成跨调用债。`step()` 预期恢复调用内闭合（0/1/N 动作），连续段机制
   为主；确需 deferred 的角落用 settle 模板（双分支 inv + 欠账申报）。
   crash-cut/持久化时序 = 明确的 future work（Perennial 方向）。

---

## 1. Phase 0：spec hardening（先行，阻塞插桩轨道）

**内容**：照 raft.tla 把原子 spec 的三个已知洞补齐——

- [ ] 新增 reject-AppendEntries 动作（对齐 raft.tla 的 AppendEntriesResponse
      success=FALSE）；
- [ ] `LFollowerAppendEntries` 补 prev-log 一致性 guard；
- [ ] `LGrantVote` 补 log-up-to-date guard。

**牵连升级**（同一工作单元内完成）：

- [ ] `ghost_log.rs`：ActionLabel/action_holds/label_compatible 扩一节（协议词汇表
      的机械扩展）；
- [ ] `ghost_log_exp.rs`：现在被静默丢弃的拒绝路径改为正经闭合 reject 动作；
      grant/append 路径补新 guard 的放电（新 guard 均为路径条件经耦合搬运，预期
      便宜；log-up-to-date 需要 last-log 比较的耦合事实）；
- [ ] `ghost_log_exp` 补顶层**签发点**（几行的定理实例化 demo——"证书 = 那一行"
      的标准落实到自身）；
- [ ] raft_refinement.rs oracle 与新 spec 的关系检视（不在关键路径，允许滞后）。

**验收**：全 crate 验证绿、0 注记；spec 与 raft.tla 的对表差异清单归档
（哪些 raft.tla 条目被建模、哪些明确 gate）。

**已裁决（用户，2026-09-06）**：

- [x] upstream 成员变更：**首投不合并**——合并推迟到扩展第 1 期（tikv plugin 的
      前置依赖之一，届时正好接上现成模型）；hardening 在当前 spec 基座上做；
- [x] 首投 feature gate：**采用默认方案**——核心 = 选主+复制+提交；confchange/
      snapshot/readindex/prevote/learner/group-commit 全 gate（差分测试时原版
      关 prevote 对齐配置）；
- [x] ③b 运行时校验器：**不做**——项目主张以 ③c 完整证明 + 性能同档 + tikv
      plugin 为准（③b 相关机制保留在方法论文档中，不在本项目执行范围）。

## 1.5 Phase A0.5：闭合性对表（第二轮 hardening，A3 的前置）

Phase 0 补的是"raft.tla 有而我们没有"的洞；A0.5 按**闭合性透镜**（"raft-rs 的
log 能否逐段闭合到 spec"——效果无动作可记或效果值不等即闭不上）补"raft-rs 有
而 spec 记不了账"的洞。预审结果见 `spec-raft-tla-alignment.md` §4，任务：

- [x] 新动作 `LRejectVote`（拒票发送）+ `LLoseElection`（败选转身）——ghost_log
      词汇表/label_compatible/桥接同步；标本闭合两者（2026-09-07）；
- [x] 放宽 `LSendAppendEntries` 与 `LHandleAppendReject`：以**新动作**
      `LSendAppendEntriesAdvance` / `LHandleAppendRejectTo` 落地（严格版保留，
      生成码 ensures 引用它们不可动）；LNextAtomic 至 16 分支；oracle/
      refinement_proof 零修改（只增析取）；标本不练这两个，留给移植版；
- [x] 配置门条款：先录入 `spec-raft-tla-alignment.md` §4.4（audit 文档 A1 才建，
      届时移入）；
- [x] 契约②视图设计定稿（2026-09-08，`raftrs-closability-preaudit.md` §1–§2）：
      三条角色冻结/影子视图（votes_granted、match_index、next_index）、消息字段汇率表、
      发射规则 E1（wire 消息是段内某语义 Send 的副本，副本数 0..N）；
- [x] **正式重跑闭合性预审**（2026-09-08，`raftrs-closability-preaudit.md` §3–§5）：
      核心路径逐效果清点完成，18 个动作 17 个有落点；新挖出 B1（raft-rs 已知 leader
      时拒票无 spec 理由 → `LRejectVote` guard 放宽为 true）、三条 `step_pre` 边界条件
      （B4/B6/B10）；`LSendAppendEntriesAdvance` 在 next_index 影子方案下无人闭合，
      同日退役（`LNextAtomic` 17 分支）。

验收：全 crate 绿 + 预审清单显示每个效果均有归属动作或视图汇率。

## 2. Phase 1：移植轨道（A1–A2，不依赖 spec，可与 Phase 0 并行开工）

**第 0 天决定**：

- [x] 钉住 tikv/raft-rs：`third_party/raft-rs.lock`（ad13f3d9 = v0.7.0-29），
      `scripts/fetch_raftrs.sh` 取回，副本 gitignored（2026-09-07）；
- [x] 裁剪清单初稿：`raftrs-port-audit.md` §3（文件级 3 项、路径级 11 项、
      配置门 9 项）；
- [x] `src/ports/raftrs/` 骨架（18 文件，镜像 raft-rs 布局，已接入 lib.rs）+
      `raftrs-port-audit.md`（纪律/T1–T9 允许清单/账本表）+ `scripts/port_diff.sh`；
- [x] 移植纪律写入 audit 文档 §1。

**A1 —— 编译通过**（最大未知库存的前置暴露）：

- [x] `verus --compile` 出 rlib（2026-09-07）。实测无需标 external：Verus 默认把
      verus! 之外的代码视为 external。A1 只触发了依赖消除（slog/rand/fail/
      protobuf/getset/thiserror/fxhash → `shims.rs` + `eraftpb.rs`），泛型/组合子/
      unsafe/排序 rustc 照单全收——T3–T6 推迟到 A2 第 0 步；
- [x] 验收：20 模块 10,001 行、逐字保留 98%，账本 `raftrs-port-audit.md` §4 覆盖
      全部 171 个 removed 行。裁决修订：confchange/read_only 也移植（缠绕太深，
      文件级删除损害结构保真），A2 保持 external。

**A2 —— exec 检查干净**：

- [x] 逐模块摘 external，清溢出/边界等纯 exec 义务（2026-09-07，R1–R2c，
      `raftrs-port-audit.md` §4.3）：20 模块全部进 verus!；raft.rs 余 24 个
      external_body，全为 gate 路径（快照/ReadIndex/confchange/group-commit/
      transfer/batch/inflight 调优）、受信构造 `new`、`&mut` 字段返回的 final 式
      模型（`mut_prs`/`mut_store`）与 `campaign(&[u8])` 测试包装；raw_node.rs 只余 `new`；
- [x] 验收："raft-rs 核心是合法 Verus 程序"——全 crate 1742 项 0 错误 0 注记；
      CI 早已通过 scons 以 `--compile` 验证 lib.rs，端口随之纳入。**A2 遗留给 A3 的
      接口契约**：`headroom`/`index_headroom`（2^64 边缘的 term/index 溢出以前置条件
      暴露）、`step_pre(m)`（网络边界的消息有效性）、`advance*` 的 `records` 非空与
      `!auto_leave`、`Raft::new` 的受信假设（hard_state.term < MAX、confchange::restore
      保 wf）。

## 3. Phase 2：插桩与耦合（A3，依赖 Phase 0 完成）

- [x] **Storage 虚拟视图 α 设计**（2026-09-07：`RaftLog::log_view` + Storage 内容模型，
      alignment §4.6；快照期只改折叠下界）：spec 的 log
      耦合到 unstable + Storage trait 的 ghost 内容模型；**α 从第一天就按
      `base_index + entries` 偏移形状设计**（不压缩时 base ≡ 0 退化）——为
      Phase 4 的 snapshot 扩展免除改老账（见 §4 热点 2）；
- [x] Storage trait 的规约级内容模型（MemStorage 先行；2026-09-07）；
- [x] **spec 硬化第三轮**（alignment §4.6 H1–H6 + H7/H8；2026-09-08）：消息类型与 raft-rs
      双射，LNextAtomic 20 分支；安全证明按历史变量重建，无 assume（`spec-hardening-r3.md`）；
- [x] **spec 文件拆分**（2026-09-08）：`raft.rs` 只留精化目标（`LInit` + raft-rs 在 gate
      配置下会闭合到的 17 个动作 + helper），阶段 1 的复合层（`LHandle*Msg`、三个严格
      单任期变体、`LReceiveVoteAndBecomeLeader`、`LTryAdvanceCommitIndex`、`LHandleMessage`、
      `LNext`）搬到 `raft_composite.rs`。转译器新增 `--extra-input`（源码拼接），
      model-check/ingestion 自动读 `<module>_composite.rs` 兄弟文件；`raft_gen.rs` 重生成
      （函数集合不变，仅顺序与 import）。
- [x] **spec 清理**（2026-09-08，同日第二轮）：`LNextAtomic` 收到 18 分支——三个严格分支
      摘掉，严格 follower-append 的无条目/prev 0 一半立成 `LFollowerHeartbeat`
      （commit = `ae_commit_after(s, lc, log.len())`）；通用动作去掉 `Any`/`To` 后缀
      （`LSendAppendEntries`、`LFollowerAppendEntries`、`LHandleAppendReject`），
      复合层的严格版加 `Strict` 后缀；oracle（raft_refinement.rs）改证严格步 ⇒ 通用步，
      `oracle_domain` 新增两条域限制（entry_term == term；减一回退落在 [1, len+1]），
      主定理加前提 `0 <= commit_index <= log.len()`。证明侧：`StepKind::FollowerHeartbeat`
      替代 `FollowerAppendStrict`，严格 `HandleAppendReject` kind 删除，`accept_post` 的
      `strict` 旗改 `heartbeat`；两处 rlimit 提到 40。ghost_log 标签表同步；阶段 1 标本
      改闭合通用动作（回退钳到 [1, len+1]、条目按自身任期入日志、心跳单独闭合）。
      frame：8 个转译动作改为整结构字面量（转译器新增脱糖：`s_ == LState{全字段}` 读成
      逐字段赋值，生成码仅字段顺序变化），`LHandleAppendResponse` 因 map 的 `=~=` 保留
      逐字段。**未做**：消息参数（`resp_*`）不是死参数——它们是 LNextAtomic 守卫和
      label_compatible 的绑定面，保留；int/u64 口径（第 4 项）另立。
- [x] **信任基最小化入口**（2026-09-08）：`Raft::valid_incoming`/`step_checked`、
      `RawNode::step_checked`（门外类型拒收）、`RawNode::new_gated`（配置门 + 空存储，
      ensures 起始状态）、`RawNode::advance_checked`（`persist_records_check`）；`step_pre`
      补 B4/B6/B10；剩余信任：Storage 实现（`persist_storage_ok`）、宿主调验证过的入口、
      abort 即安全。详见 `raftrs-closability-preaudit.md` §7；
- [x] B1（2026-09-08）：`LRejectVote` 去掉 guard，安全证明零修改通过；
- [ ] coupled/c_bound/卫生条款誊写（Progress/ProgressTracker ↔ match/next_index；视图 V1–V3）；
- [ ] 写入三件套铺满标记路径（标本模板照抄）；发射耦合挂 `r.msgs` 入队处；
- [ ] 组合点合同（步进/Ready 循环）：预期连续段纪律为主（两刀减压后）；deferred
      角落用双分支 inv + 欠账申报（settle 模板）；
- [ ] 验收：coupled/log_inv/wf 全程携带，全 crate 绿。

## 4. Phase 3：闭合、定理与保真证据（A4 + 交付面）

- [ ] close 落点标注 + 每动作 guard 内核（quorum 计数等直接搬 ghost_log_exp 的
      已证模式）；
- [x] 签发点：顶层定理实例化（2026-09-08，`raftrs-composition.md`）：单节点
      `theorem_log_refines` + 组合定理 `theorem_compose`（N 份证书 × 因果调度 ⟹
      `IsValidRaftBehavior`）+ `theorem_compose_safety`（⟹ `RaftSafetyInvariant`）+ 桥
      `Raft::lemma_node_cert`（`inv ⟹ node_cert`）。环境假设一条：传输只投递真包（`causal`）；
- [ ] **可运行性交付**：five-node example 改造为宿主（事件循环+serde 序列化+
      MemStorage）跑通；
- [x] **基准对拍**（2026-09-07，audit §7；A3 后重量）：移植版 vs 原版 raft-rs（零开销主张的实测数）。测量边界对齐
      主张边界：**主基准进程内、不序列化**（两侧直传内存 struct，量纯协议逻辑——
      serde/protobuf 是 harness 变量，排除在被测路径外）；E2E 带网络的数字仅作
      次要参考，注明两侧线格式不同、不构成对比主张；
- [x] **差分测试**（2026-09-07，audit §6：80/80 痕迹逐字节相同；`scripts/bench/raftrs/diff.sh`）：
      移植版与原版并排喂同一输入序列逐步对拍（保真的动态证据链）；A3 后作为回归检查重跑；
- [ ] diff 审计报告定稿（diff-1 分类账 + diff-2 纯加行 lint 结果 + 差分测试结果）；
- [ ] 负担实测账：人时/行数/机械-内核比例（回应"负担守恒"攻击的数据）。

**验收 = 首投证据线齐备**：③c 定理 + 审计桥 + 可运行 + 基准 + （可选 ③b）。

## 4.5 全量排期（2026-09-22 裁决，覆盖 §4 剩余项与 §5 全部扩展项的执行顺序）

用户裁决 2026-09-22：§5 里"spec 未建模"的两块（成员变更、快照）和"etcd/raft-rs 优化与扩展"
的全部（pre-vote、priority、check_quorum、ReadIndex、leader transfer、learner、group commit、
batching、提议转发）**都要做**。本节给出执行顺序；各项的技术理由仍在 §5 原处，此处只排序。
排序原则三条：**先做能给后面所有事当乘数的；先做便宜且独立的；动地基的单独成一期。**

### 里程碑 1：首投证据线（约 2 周）

**顺序修订 2026-09-22（用户质疑"bug 不该由复现测试找出来"后）**：演绎验证给出的是"此站点需要前提 X，
否则 panic"；¬X 是否可达，要么从周围逻辑证出 X 恒成立（不是 bug），要么证不出（候选）。候选变确认需要
一个见证执行——模型检查器把两步捆在一起自动给反例，我们没有，见证只能人写，形式是测试。所以
**发现归验证器，复现测试只是报告工件**；顺序必须是验证器先标出站点，测试只做见证。据此把 0b-0 提到
最前，并加一个"自我移除探针"，让 `maybe_commit` 那条由验证器正式标出，而不是绕过验证器去写测试。

| # | 事项 | 估计 | 为什么在这 |
|---|---|---|---|
| 1 | **0b-0 panic-freedom**（`shims::abort` → `requires false`；门内路径应基本直接过）——**✅ 2026-09-22 完成**：1833 verified / 0 errors，受信残留 2 处（`abort_alloc`），账与验证器标出的站点清单见 port-audit §4.5；新标出一处公开入口候选（`config.applied > commit` 启动后首次 `advance()`），归 0b-1 见证 | 1–2 天（实耗 1 天） | **乘数**：之后每次开 gate 自动带 panic 义务；也是"验证器先说话"的前提 |
| 2 | ~~**自我移除探针**~~ ——**2026-09-22 跳过**（用户裁决）：放宽的是我们自加的 gate 不变量，验证器标出的站点仍要靠成员变更语义判可达，等于把 M4 的结论提前臆造一遍；`maybe_commit` 的 unwrap 留到 M4，作为成员变更进 gate 后由验证器在真实语义下标出的第一个产出 | — | 原理由（清单即结果、给 M4 探路）经复核不成立：清单可预测，M4 难点在 rank 索引空间而非这些站点 |
| 3 | **0b-1 复现测试**——**✅ 2026-09-22 完成**：两处验证器标出的站点（`MsgReadIndex` 空条目 R2c；`config.applied > commit` 启动后首次 `advance()`，验证器在 `new_gated` 上标出）都在上游 ad13f3d 上见证 panic，测试在 `origbench/tests/witness_0b1.rs`，账见 port-audit §4.5；`maybe_commit` 的 unwrap 归 M4 | 半天（实耗半天） | 报告工件，不是发现机制；论文措辞是"验证器标出 N 处、确认其中 M 处可达" |
| 4 | **可运行宿主**（five-node example → 事件循环 + serde + 独立进程；`sched` = 事件循环次序，`causal` 由传输层保证） | 3–5 天 | Phase 3 唯一还有技术内容的一项；把 A4 的环境假设落到实处 |
| 5 | diff-2 lint 脚本 + 审计报告定稿 + 负担实测账 | 2–3 天 | 在这个稳定点结账；gate 扩后报告要更新，但基线先定 |

到此首投证据线齐：完整链 + 宿主 + 差分 + 基准 + 账本 +（若复现）两个可上报的 bug。

### 里程碑 2：便宜且独立的扩展 + 找 bug（约 3–4 周）

每项只碰 handler 局部证明，不动 `c_bound` / `rank` 地基，互不阻塞：

| # | 事项 | 估计 | 备注 |
|---|---|---|---|
| 5 | **pre-vote + priority** | 3–5 天 | α 把 `PreCandidate` 映成 Follower，pre-vote 轮在 spec 里是 stutter；priority 只影响拒票而 `LRejectVote` 守卫已是 `true`（B1）。0b-0 的配套：验 #511（term 0 拒低优先级 PreVote ⇒ 响应 term 0 ⇒ `send()` 断言）是否真证不出来 |
| 6 | **group commit**（`use_group_commit` 分支进 gate，试闭 `LAdvanceCommitIndex`） | 2–3 天 | tikv 特有、决定提交位置，prove-or-find 最好的靶子（§5 0b 第 1 项） |
| 7 | **小扩展包**：提议转发、leader transfer、check_quorum | 3–5 天 | 转发 = follower stutter + leader 的 ClientRequest；transfer = 目标节点的 Timeout（`CAMPAIGN_TRANSFER`）。**更正 2026-09-22**：check_quorum 的 step-down 是 leader 在**同任期**转 follower，spec 里没有这个动作（`LLoseElection` 要 Candidate，`LStepDown` 要更高任期），需加一个 `LAbdicate` 动作并在安全证明里补这一支（同任期不可能再选出 leader，不变量不受影响，改动小但确实是 spec 改动）。另：M2 四项里凡引入门外消息类型的（pre-vote、转发、transfer）都要先把 `wire_ok` / E1 放宽到允许"零语义消息"的 wire 消息（方法层，一次做好三项共用） |
| 8 | **batching**（`max_size_per_msg > 0`、`batch_append`；R1 捆包视图 / R2 ghost 分解 / R3 修改即重发，见 §5 第 0 项） | 1–2 周 | gate 与真实部署最大的差距（tikv 用 1MB）；`msg_view` 从函数变关系，`lemma_follower_append_action` 归纳化 |

### 里程碑 3：扩 spec 但不动地基（约 1–2 周）

| # | 事项 | 估计 |
|---|---|---|
| 9 | **ReadIndex（Safe 模式）**：spec 加读动作 + "applied 追上 commit"的单调守卫；插桩 `read_only.rs` | 1–2 周 |

### 里程碑 4：动地基的两期（约 5–8 周）

| # | 事项 | 估计 | 为什么最后 |
|---|---|---|---|
| 10 | **成员变更 + learner**（joint consensus） | 3–5 周 | 最贵也最有风险：`servers` 从常量变状态，quorum 守卫变联合，`c_bound` 重写；**A4 的 `rank` 索引空间假设静态 voter 集，须重设计为静态全集上的动态子集**（`WellFormedRaftDistributed` 的 `servers == range(0,N)` 要改）；spec 可从 upstream tla-rs 拿，安全证明要扩到动态配置。learner 捆在这里——它本来就是成员变更的一步（先加 learner 再提升），且要把 gate 的 `progress.dom() == voters` 放宽为 `voters ⊆ progress.dom()` |
| 11 | **快照 / 压缩 + request_snapshot** | 2–3 周 | spec 加 truncation 动作与 InstallSnapshot；α 已按偏移形状预留（§3）；PortStorage 要能压缩；安全证明加"快照 = 已提交前缀"。**依赖 10**：快照携带 ConfState，`restore` 要应用配置 |

10 排在 9 之后是权衡过的：它改地基，理论上早做能让后面的证明一次到位；但它也是最大的不确定项，
先把独立的都收进来，即使 10 超期，前面的成果不受影响。

### 明确留在门外（论文写明理由）

- **lease read**（`ReadOnlyOption::LeaseBased`）与 **check_quorum 的时钟语义本身**：依赖时间假设，
  clock-free 的 spec 里不可证。check_quorum 的 step-down 动作可以进（第 7 项），"为什么此时
  step down 是对的"不证。
- **apply-unpersisted**（`max_apply_unpersisted_log_limit`）：只有建模重启才能暴露。

### 三条执行纪律

- **总量**：里程碑 2–4 约 10–15 周；做完后 raft-rs 除上面两条外全部在 gate 内。
- **Case study 是并行轨道**：trust-quorum（路线 B，最快出结果）可在里程碑 2 期间起手，不占本线
  关键路径；smoltcp 的 RFC spec 是长杆，越早起越好。见 `case-study-slate.md`。
- **每期结束重跑三件套**：pinned + rolling 全量验证、差分测试（gate 扩后两侧配置同步放开）、基准。
  审计 §3.3 的配置门表每开一项少一行——那张表就是覆盖率的进度条。

## 5. Phase 4+：分期扩展与终局（首投后）

> 执行顺序以 §4.5（2026-09-22）为准；本节保留各项的技术理由与设计要点。

按现成度排序的 spec/移植扩展（每期 = spec 模块 + 协议词汇表扩节 + 被 gate 路径
补插桩；log 层万能表不动，旧动作证明零重审）：

1. **成员变更**：upstream tla-rs 模型现成（合并裁决通过即得）；已知非增量点：
   `servers` 从常量入状态，波及 quorum guard 与 c_bound（玩具规模实测 ~0.5–1 天）；
2. **snapshot/压缩**：模式四（信息销毁），log 天然免疫；spec 侧加 truncation
   动作；α 已按偏移形状预防（§3），老账不动；
3. **ReadIndex**：读动作 + "applied 追上"单调 guard；lease 涉时钟，永久出界声明；
4. **prevote/learner/priority**：按投稿价值排。

**0（插队，首投证据线跑通后第一件）：放开 batching（B6 / `batch_append`）。**
裁决 2026-09-08。raft-rs 默认 `max_size_per_msg = 0`（一条消息一条 entry，B6 即默认值），
但 tikv 生产配置是 1MB，多条 entry 一起复制是它的正常路径，所以这是 gate 与真实部署之间
最大的一条差距，且不需要扩 spec 的动作集合（spec 保持单条目，与 raft.tla 一致）。
方法层要新增三条规则并写进方法章节（用多条目 append 作例子，各附一句健全性论证）：

- **R1 捆包视图**：一条 wire 消息 ↔ k 条语义消息（`msg_view` 从函数变成关系；k = 0 也
  允许——心跳响应目前硬塞成 `AppendResponse{match_index: 0}`，可改为零条语义消息）。
  E1 相应推广为"一条 wire 消息对应一捆语义 Send"。发送侧 `append_send_ok` 从"至多一条"
  改成"自 prev+1 起连续一段"，`ghost_emit` 一条消息记 k 段。
- **R2 ghost 分解**：一次 exec 写 ↔ k 个 spec 动作。follower 的 `maybe_append` 只写一次
  （一次 `truncate_and_append` + 一次 `commit_to`），ghost log 推 k 组
  `(Recv_i, Set(RaftLog, 前 i 条的视图), Set(CommitIndex, min(lc, prev+i)), Send(resp_i), Close_i)`；
  中间视图纯 ghost 计算，只在出口要求 `coupled`；前 k−1 个响应 0 份 wire 拷贝（E1 允许）；
  prev 不匹配时第一条 Recv 关 `LRejectAppendEntries`，其余回滚。健全性：trace 由逐个验证的
  `Close` 构成，故是 spec 执行；exec 状态只在出口被要求等于 replay。
  `lemma_follower_append_action` 变成对 k 条目的归纳。
- **R3 修改即重发**：`try_batching` 会改写队列里已记过 `Send` 的 `MsgAppend`（追加 entry、
  更新 commit），破坏现有 `wire_ok`。规则：合并时刻按当前状态重新记一捆 `Send`（此时每条
  都是合法 `LSendAppendEntries`），旧 `Send` 留在 log、0 份拷贝；`wire_ok` 改为"队列里每条
  wire 消息的每个组件在 log 里有 `Send`"，合并时重新建立。

三条都不触发 mover/swap（写序列不呈 `a1 b1 a2` 形状）；它们补的是方法在"代码比 spec 粗"
这个方向上的粒度错配（swap 处理的是"代码比 spec 细"）。预期成本：耦合层 + 两条引理的
归纳化，raft-rs 代码零改动；`step_pre` 的 B6/B15 相应放宽为"连续一段"。

**0b-1：给验证器已标出的两处"潜在 panic"写复现测试（见证，不是发现；顺序见 §4.5 里程碑 1）。**
裁决 2026-09-09（分类见 `raftrs-port-audit.md` §4.4）。A2 清 exec 义务时撞出的一批站点里，
按可达性分类只有两处值得追，且都只差一个复现：

1. **`MsgReadIndex` 不带条目 → `m.entries[0]`**（`raft.rs:3570`）。代码自身注释写明这条消息
   "is also forwarded to leader"，即来自网络；上游 `step()` 是 public 且**不做任何入参校验**
   （本端口的 `valid_incoming` 是我们自加的，原版没有）。畸形/截断消息可崩掉 leader。
2. **`maybe_commit` 的 `get_mut(self_id).unwrap()`**，与 Specula 发现 #3 成链：leader 把自己移出
   配置后不会 step down（Specula 已复现），而此时 progress 已不含自己，下一条 AppendResponse 即
   命中 unwrap。若成立，#3 的后果是崩溃而非他们报告的活性问题。

复现对 panic 很便宜（`#[test]` + `catch_unwind`；Specula 那四个发现也全是这样复现的，没有一个
来自 TLC）。**测试写在原版 raft-rs 上，不动本端口。**

**0b（与 0 并列，首投证据线跑通后）：扩大 gate 到 tikv 自己写的部分（prove-or-find）。**
裁决 2026-09-08，2026-09-09 升级为既定范围：raft-rs 这条线做完 Phase 3 后，**一定**要把 tikv
自有逻辑纳入验证范围，不再是"可选探索"。理由（2026-09-09，对照 Specula arXiv 2607.25333）：
用户量与 bug 数在他们的数据里反相关（Sui 7.7K 星 2 个 bug、Aptos 6.4K 星 1 个还被否，
vs Autobahn 17 星 21 个、spdm-rs 58 星 10 个），成熟系统的 bug 只可能在"该项目自己加的、
被检验最少的"代码里；而我们当前的 gate 恰好划在 etcd 翻译的主干上，等于主动避开了它们。

**0b-0（先做，与 group commit 并列）：把 abort 变成证明义务（panic-freedom）。**
现在 `fatal!` / `panic!` 经 shim 的 `abort` 被列为受信（B7），等于放弃了一整类 bug。改成
`requires false` 后，Verus 的 panic-freedom 是**无界**的（模型检查要到达那个状态才报），
且**不需要协议 spec**，成本只有 port 侧的局部不变量。外部证据：Specula 在 Sui 共识核心找到的
2 个 bug 全是 panic 且至今未修，Autobahn 21 个里 5 个是 panic，raft-rs #511 也是。
配套动作：开 prevote + priority，验证 #511（term 0 拒低优先级 PreVote ⇒ 响应 term 0 ⇒
`send()` 断言不成立）是否如预期证不出来。

门内主干是 etcd/raft 的翻译，A3 未发现 safety bug（预期内）；找到 bug 会显著
加强 story，而概率最高的地方是 raft-rs 自己加的、etcd 没有的逻辑。方法：把目标纳入 gate，
试着闭合；证不出来的地方就是 bug 候选（或 spec 未建模），证出来则是"raft-rs 扩展被证安全"的
正面结果（已有一例：`maybe_commit_by_vote` → `LCommitByVote`，在安全证明里证过）。按
"raft-rs 特有 × 小 × 与 safety 相关"排序：

1. **group commit**（`maximal_committed_index` 的 `use_group_commit` 分支：按 `group_id`
   分组、`single_group`、`min(m.index, quorum_index)`）：决定提交位置，直接关 safety；tikv 特有；
   一两天。`committed_index` 的多数派见证证明（A3）就在旁边，把 group 分支纳入即可。**先做这个。**
2. **request snapshot**（follower 主动请求快照：`request_snapshot`、`pending_request_snapshot`、
   leader 侧 `maybe_decr_to(request_snapshot)`）：raft-rs 特有，与 progress 状态机纠缠；
   需要快照进 spec（第 2 期）。
3. **priority 选举**（`priority` / `get_priority` / 拒票条件）：raft-rs 特有，放开 gate 即可；
   偏活性。
4. **joint consensus**（etcd/raft-rs 历史 bug 最多的区域）：随第 1 期成员变更。
5. **apply-unpersisted**（`max_apply_unpersisted_log_limit`）：只有建模重启才能暴露；出界。

预期放平：这些逻辑都可能是对的；那样 story 的可写点是"门内主干零 safety bug + 若干 raft-rs
特有扩展被证安全 + 19 条信任边界清单（B 列表）"。

**终局：tikv drop-in（= 项目成功判据）。** 三环结构（tikv 不动 / 薄适配壳：
raft-rs 同名 API + protobuf 互转 / 验证核心）。门槛是功能覆盖（≥ 1+2+3 期——
成员变更合并即第 1 期的入场券），不是架构。中间里程碑：对 `raft` crate 其他
消费者的 drop-in 存在性证明（Phase 3 的 example 即雏形）。验收：tikv 集群以
验证核心跑通功能测试 + tikv 级压测与原版同档。

## 6. 显式的非目标与推迟项

- 自动化（生成器/宏/完整性 lint 工具化）：follow-up；本阶段全手工，但插桩形状
  即未来生成器的输出模板；
- 多语言（Go/C++）：follow-up；
- crash/持久化时序（crash-cut 语义）、多线程（§10）、liveness：明确出界声明；
- ③b 运行时校验器：**裁定不做**（2026-09-06）——项目成功判据为 ③c 完整证明 +
  性能同档 + tikv plugin；③b 作为方法论层面的降档通道保留在设计文档中，
  不进入本项目执行。
- Restart（崩溃重启）：**裁定不建模**（2026-09-08）。raft.tla 主干有此动作；对 tikv
  是真实差距（`RaftLog::persisted`、hard_state 为此存在），但持久化时序已随
  crash-cut 语义出界。`spec-raft-tla-alignment.md` §6 记录缺口。
- upstream 成员变更 spec 的合并：**首投不合并**（2026-09-08）。理由：首投配置门本就
  排除成员变更，port 的 confchange 永久 external，合并后 spec 多出实现闭合不到的动作；
  upstream 改的是类型层（`LLogValue` 枚举载荷、`LMembershipConfig`），会连动 18 个动作、
  ghost_log 的 `LogValue`/`replay` 与 12k 行安全证明；raft-rs 的 joint consensus
  （ConfChangeV2/learner/auto_leave）与 upstream 模型未必对得上，最终可能按 raft-rs
  重写。留门：α 的 `value_view` 保持不解释（载荷换枚举不动 log 耦合）；只 cherry-pick
  upstream 的 CI/工具修复。时机：首投证据线跑通后作为扩展第一期单独立项。

## 7. 风险清单（按杀伤力）

| 风险 | 现状 | 对策 |
|---|---|---|
| Verus 子集意外拒收（trait/泛型深水区） | 未知量最大 | A1 前置暴露；Storage 单态化兜底 |
| Storage 虚拟视图 α 复杂度 | 真设计题 | MemStorage 先行；偏移形状预设计 |
| SMT 规模（真实 handler 体量） | rlimit(300) 有先例 | seg-view 压义务；按 handler 拆分；rlimit 预算 |
| spec 对表争议（粒度裁决） | 判据已立 | 每次动 spec 援引 raft.tla，裁决入 audit 文档 |
| 工程 grind（数百写入点手工插桩） | 纯量 | 模板照抄；进度按 handler 计数可视化 |
