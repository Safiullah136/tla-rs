# 探针报告：raft-rs 源码的 Verus 子集兼容性

> 实测报告，2026-09-06
> 对象：tikv/raft-rs @ `ad13f3d90780f53aea2488c6a4b76c0d334bf136`（master，depth-1）
> 方法：启发式逐行扫描（`scripts/raftrs_compat_probe.py`，剔除 `#[cfg(test)]` 块）
> + 热点函数人工抽样。回答的问题：能否"直接在 raft-rs 上证明"；移植（diff-1）
> 的真实体量与分布；A1 里程碑的风险修订。

---

## 0. 结论先行

1. **"整体标 external 以免移植"不可行,数据坐实了粒度错配**：不兼容构造以语句为
   粒度嵌在协议核心函数体内（`step()` 抽样：15 行 `info!` 宏嵌在纯子集 if/else
   中间）。external 的最小单位是函数——要么改那几条语句（=移植），要么把协议核心
   整函数移出验证区（证书自毁）。
2. **移植体量有界且分布友好**：非测试代码 7,265 行；预计**逐字保留 ~85–90%**，
   其余为四类语义等价变换（删除 6.5%、行内 1:1 编辑 ~5%、局部展开 ~2–3%、
   签名/结构变换 31 处）。结构（分解/调用图/语句序）保真 100%。
3. **深水区只有一处**：泛型/trait 络合（`Raft<T: Storage>` 贯穿 + Deref 套娃 +
   实参位 impl-Trait，共 31 个签名点）——对策是**单态化**（一次性结构决定）。
   其余全部确认为浅水。
4. 三个设计决定被探针提前逼出（§4）。

## 1. 总表（非测试行；`probe.py` 输出节选）

| 文件 | loc | 组合子链 | slog宏 | protobuf | 泛型/trait | unwrap/断言 | 闭包 | 排序 | 备注 |
|---|---|---|---|---|---|---|---|---|---|
| raft.rs | 2131 | 31 | **79** | 153 | 8 | 30 | 43 | 0 | 协议主体;日志最密 |
| raft_log.rs | 1558 | 39 | 7 | 52 | 3 | **116** | 22 | 0 | A2 义务大户 |
| log_unstable.rs | 440 | 20 | 0 | 18 | 0 | 24 | 7 | 2 | |
| raw_node.rs | 559 | 2 | 1 | 46 | 2 | 13 | 4 | 0 | Ready 组装 |
| tracker.rs | 237 | 19 | 0 | 14 | 1 | 0 | 7 | 0 | ProgressMap=HashMap ✓ |
| tracker/progress.rs | 154 | 0 | 0 | 2 | 0 | 1 | 2 | 0 | 几乎纯子集 |
| tracker/inflights.rs | 142 | 0 | 0 | 0 | 0 | 7 | 3 | 0 | 几乎纯子集 |
| storage.rs | 559 | 6 | 0 | 19 | 2 | 29 | 2 | 0 | trait 定义处 |
| quorum/majority.rs | 183 | 10 | 0 | 2 | 2 | 4 | 4 | **4** | 含全库仅有的 2 处 unsafe |
| quorum/joint.rs + quorum.rs | 118 | 3 | 0 | 2 | 4 | 0 | 1 | 0 | |
| （gate 出场）confchange/* + read_only | 496 | 12 | 0 | 12 | 0 | 2 | 3 | 0 | 直接裁剪收益 |
| 其余(config/util/errors/status/lib) | 790 | 6 | 0 | 46 | 8 | 33 | 5 | 1 | 多为外围 |
| **TOTAL** | **7265** | **148** | **87** | **366** | **31** | **259** | **103** | **7** | |

（另：`VecDeque` 6 处——3 在被 gate 的 read_only、3 在 raw_node 的 ReadState 队列
→ 换 Vec；`HashMap` 43 处——vstd 已覆盖 ✓；`mem::take` 系 6 处；`format!/String`
19 处——集中在 errors/Display，外提；**浮点 0、核心区 unsafe 仅 2 处** ✓。）

## 2. 分渠道处置账（diff-1 的允许变换清单，带实测量）

| 渠道 | 量 | 变换 | 风险 |
|---|---|---|---|
| **slog 宏删除** | 87 次调用 = **501 物理行（6.5%）** | 整块删除或 feature 门 | 零（spec 无关,frame 白给）;单项体积最大 |
| **protobuf 访问器** | 366 处 | 类型换自有结构后 `get_x()`→`.x` 逐行 1:1 | 零;行位保真 |
| **组合子→显式循环** | 148 处（闭包 103 大半与之重叠） | 局部展开,~2–4× 行数;集中在 raft_log/raft/tracker | 低;每处独立、语义等价可逐一目检 |
| **泛型/trait 单态化** | 31 个签名点 | `T: Storage` 钉成具体存储类型;`Raft`/`RaftCore` 的 Deref 套娃摊平为显式字段;实参位 impl-Trait（AckedIndexer/IntoIterator/Into<Bytes>）改具体类型 | **唯一结构性变换**;一次性决定,机械执行 |
| **unsafe 消除** | 2 处（同一函数） | `committed_index` 的 MaybeUninit 栈数组优化——直接采用其自身的 Vec 分支 | 零 |
| **exec 义务（留给 A2）** | unwrap/expect/断言 259 处 + `?` 32 处 + 溢出算术 | 不变换,逐点小证明;raft_log.rs 独占 116 处是 A2 主力 grind | 量大,平凡 |

## 3. 热点抽样（定性证实）

**`Raft::step()` 开头 40 行**：term 检查的 if/else 级联——字段比较、u64 算术、
枚举匹配，**全部原生在子集内**；中间嵌一个 15 行的 `info!` 宏（带格式化与 `?m.get_msg_type()`）。
删宏即净化，逻辑行零改动。这是"语句级嵌入"论的实物证据，也是移植保真度的
定性上界展示。

**`MajorityConfig::committed_index()`**：全库最密的单函数——unsafe 栈优化 +
`sort_by(闭包)` + 实参位 `impl AckedIndexer` 三合一。它是 raft-rs 的 quorum 算法：
**收集各节点 acked index、降序排序、取第 quorum 位**（选择中位数式），与我们
ghost_log_exp 已证的计数式 quorum（数够票即过）算法不同。见 §4 决定 2。

## 4. 探针逼出的三个前置设计决定

1. **单态化方案**（已裁决，2026-09-06）：`T: Storage` 钉成自有具体类型
   `PortStorage`——MemStorage 语义**减 RwLock**（单线程移植，避开内部可变性）,
   普通 struct、全内存、零 external_body,ghost 内容模型直接挂其上（首投最强
   证书形态）。接口形状照抄 Storage trait（**含 Result 返回**——首投期证明
   Compacted/Unavailable 不可达[不压缩/无快照两刀的直接红利,raft_log 的 116 处
   unwrap 大半因此变便宜]，为 tikv 阶段留位）。可插拔性不经类型参数恢复,经
   **实现体**恢复：tikv 阶段 PortStorage 方法体经 external_body 转发 PeerStorage
   （类型与规约不变,后端遵约成为 trusted I/O 合同）；Verus trait 成熟后再泛型化
   为远期选项。`Raft`/`RaftCore` 劈分保留、Deref 魔法拆为显式 `self.r.x`
   （借用拆分动机在 Verus 下同样成立,不得合并）。
2. **排序式 quorum 的验证对应物**（已裁决，2026-09-06）：走**路 A**——换上带规约
   的插入排序（ensures：降序 ∧ 与输入 multiset 相等；n≤7 时 std 内部本就回退到
   插入排序，性能等价）+ 桥引理
   `sorted_desc(m) ∧ v == m[quorum-1] ⟹ |{i: input[i] ≥ v}| ≥ quorum`
   （只需此单方向——spec 允许保守推进，最大性不必证；原料 = repl_set 基数机械）。
   原版的 MaybeUninit 栈优化以安全等价形式保留（`[Index::default(); 7]` 定长数组
   + 长度）；`use_group_commit` 分支（tikv 扩展，spec 未建模）gate 掉。
   记入 Phase 3 guard 内核清单。附带立为变换日志条款：允许变换清单的每一类均须
   满足"性能等价或可论证优于"（本条及组合子/日志/protobuf 四类均已逐条核过）。
3. **entry data 按不透明字节透传**：`Bytes` 仅 raw_node 5 处（propose 入口的
   `impl Into<Bytes>`）——验证类型里存 `Vec<u8>` 透传,协议不解释 payload。

## 5. 对 roadmap 的修订

- A1 风险表的"Verus 子集意外拒收"从最大未知**降档为已测量**：深水只有泛型络合
  一处,对策（单态化）已定;其余渠道全部有逐处可数的机械变换。
- gate 收益实测：confchange/read_only 共 ~500 行直接出场。
- A2 工作量可估：~260 处 unwrap/断言 + 溢出义务,raft_log.rs 为主战场。
- 移植保真的论文数字有了基线：**结构保真 100%,逐字保留 ~85–90%**,
  变换四类各有精确计数——审计报告（`raftrs-port-audit.md`）按本表分类记账。
