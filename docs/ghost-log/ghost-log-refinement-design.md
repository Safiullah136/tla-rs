# Ghost Log：连接实现与 TLA Spec 的可验证中间层

> 设计文档，2026-08-06
> 实验代码与数据：见文末「实验复现」

---

## 1. 动机

### 1.1 现状的两条路都不通

**路线 A：spec → impl（tla-rs 现在做的）**

从 Verus TLA spec 生成实现 + refinement 证明。问题：

- 生成代码的性能天花板是手工调优的 80–85%（Phase 40–50 打了十个阶段）
- 手写代码量（`src/implementation/` 15,670 行）反而超过生成代码（`src/generated/` 10,002 行）
- `LNext`（事件循环/调度器）在全部 9 个非 RSL 协议里都在 `skip_functions` 中——协议"什么时候执行哪个动作"这一层完全不在验证范围内
- 规约被迫写得和实现一样具体（`Map<u64,u64>`、逐字段的消息定义、`s.log@.len() < u64::MAX` 这类溢出条件），抽象的收益消失了，成本还在

**路线 B：impl → spec 自动抽取**

从实现自动提取 TLA 状态机。问题在原理层面：

- log 是**一条** behavior，state machine 是**一组** behavior
- guard 是反事实的（"什么条件下*可以*发生"），任何 trace 里都没有这个信息
- 实测：从 trace 反推表达式，少一条翻译规则（`term := term + 1`），action 数从 26 爆到 10,591

### 1.2 本方案的位置

不做自动抽取。**spec 单独手写，实现里挂 ghost log，证明 log 精化 spec。**

关键在于：**把"需要推理代码"的部分和"纯 log 层推理"的部分分开**，前者做成可逐条 discharge 的接口契约，后者做成一次性证明。

---

## 2. 核心思路

### 2.1 架构

```
任意可解析、可运行的 Rust 实现  +  ghost log 插桩
              │
              │  P（三条接口契约，逐条 discharge，见 §4）
              ▼
        log 层：Recv / Send / Set，每段带 action 名标签
              │
              │  定理：∀ log 满足 P ⟹ log 精化 spec        ← 真正证明
              ▼
        手写的 Verus TLA spec
```

**核心主张**：定理那一半是证过的；不确定性全部集中在 P，而 P 可以逐条列出、逐条说明保证手段和盲区。

### 2.2 log 记什么

```rust
enum Entry {
    Recv(Message),          // action 起点，提供 action 参数
    Set(Field, Value),      // 对协议状态的一次修改，记具体值
    Send(Message),          // action 的输出
}
```

**不记控制逻辑。** action 名作为标签记录（用于给析取支提供 witness、以及诊断），但 guard 的**条件**不进 log。

理由见 §5.3。

---

## 3. 形式对应关系

### 3.1 三个组件

**① `replay` —— 从 log 恢复抽象状态**

因为 `Set(f, v)` 记的是具体值，抽象状态可以直接折叠出来：

```rust
spec fn replay(log: Seq<Entry>) -> LState
    decreases log.len()
{
    if log.len() == 0 { LInitState() }
    else {
        let s = replay(log.drop_last());
        match log.last() {
            Entry::Set(f, v)                => s.update(f, v),
            Entry::Recv(_) | Entry::Send(_) => s,
        }
    }
}
```

**② 分段 —— 把平坦的 log 切成 action**

```
log:  Recv(m1) Set(term,5) Set(vote,2) Send(m2) | Recv(m3) Set(...) | Tick Set(...)
      └───────────── 一个 action ─────────────┘  └── 下一个 ──┘
```

边界 = `Recv` 或自发触发（`Tick`）。

**③ 耦合不变量 —— 把 log 钉在现实上**

没有这条，log 可以是纯虚构：

```rust
spec fn coupled(self) -> bool { alpha(self) == replay(self.log@) }
```

### 3.2 对应表

| log 里的东西 | spec 里的对应 |
|---|---|
| 一段（`Recv` 起，到下一个边界止） | 一个 action |
| `Recv(m)` | action 的参数 |
| `Set(f, v)` × N | `s → s_` 的更新 |
| `Send(m')` × K | `sent_packets` |
| `replay(log.take(b))` | 段起止的抽象状态 |

### 3.3 Refinement 定理

```
实现运行产生 ghost log L,则

    LInit(replay(L.take(0)), c)
  ∧ ∀ 相邻边界 b_i < b_{i+1} :
        LNext( replay(L.take(b_i)), replay(L.take(b_{i+1})), c )
```

`LNext` 是各 action 的析取，证它 = 选中正确的一支，证明其 guard 成立、更新匹配、sent 匹配。

### 3.4 变成归纳不变量

Verus 只能逐函数证 `requires/ensures`，没法直接证"整条执行满足某性质"。所以：

```rust
spec fn refines(log: Seq<Entry>) -> bool {
    &&& LInit(replay(log.take(0)), c)
    &&& forall|i: int, j: int|
            adjacent_boundaries(log, i, j) ==>
                LNext(replay(log.take(i)), replay(log.take(j)), c)
}

spec fn inv(self) -> bool {
    &&& alpha(self) == replay(self.log@)                        // 耦合
    &&& refines(self.log@.take(last_boundary(self.log@)))       // 只要求【已闭合】的段
}
```

最后一行是关键：**只对已闭合的 action 要求精化**，正在进行中的段不作要求，否则中途状态无法满足不变量。

每个函数挂：

```rust
fn handle_request_vote(&mut self, m: &Message) -> Vec<Message>
    requires old(self).inv()
    ensures  self.inv()
```

归纳假设成立 → 逐函数放电 → 全局定理成立。

（这与 Lion 的 `progress_inv` 结构相同，只是内容从活性换成了精化。）

### 3.5 逐函数义务的形态

当一个函数闭合了一个 action：

```
已知:  old(self).inv()                              归纳假设
       log' = log + [Set(term, m.term), Set(vote, m.from), Send(resp)]
       段起点 b

要证:  LNext(replay(log.take(b)), replay(log'), c)

做法:  选中 LGrantVote 一支，证
         guard:   m.term >= replay(log.take(b)).current_term ∧ ...
         update:  replay(log').current_term == m.term ∧ ...
         sent:    seq![resp@]
```

`update` 和 `sent` 是纯定义展开（标量情况下 SMT 自动完成）。**只有 guard 需要真正的推理。**

---

## 4. 接口契约 P

### 4.1 三条

| | 内容 | 保证手段 | 盲区 |
|---|---|---|---|
| **①** | **良构**：分段正确、每段带 action 名 | 静态语法检查 | 嵌套调用、自发动作的边界规则须预先定死 |
| **②** | **耦合**：每次改协议状态紧邻一条 log 追加 | 静态支配/污点分析 | 别名、间接调用、宏展开 |
| **③** | **GuardsHold**：每段起点的抽象状态满足该 action 的 guard | 三档叠加，见 §4.2 | 见 §4.2 |

注意 ② 和 ③ 的盲区是**同一个**——都依赖"语法分析找全了所有状态修改点"。

```
② 找全修改点  →  ③ 在每个点上分析 guard  →  健全
② 漏了        →  ③ 无从谈起
```

### 4.2 ③ 的三档，盲区不重叠

```
③a  轻量静态分析
    syn 解析 AST + 仅在标记字段上做符号执行，其余一律 Opaque
    Opaque 的合取项直接丢弃（过近似，安全方向）
    覆盖：所有【可分析】路径，含测试没跑到的
    要求：代码【可解析】—— 不要求 Verus 可验证        ★ 关键性质

③b  运行时断言
    log_action() 内求值 guard，不成立即 panic
    覆盖：所有【实际跑到】的路径
    要求：无 —— 能跑就行
    效果：任何存在的 log 必然满足 GuardsHold（否则程序已崩）

③c  Verus 证明（可选，代码可验证时）
    覆盖：所有执行
```

**③a 覆盖"测试没跑到但能分析"，③b 覆盖"能跑到但分析不了"。**

③a 的一个重要性质：因为它只跟踪标记字段（几个标量），其余全部 Opaque，**它不需要理解迭代器链、闭包、protobuf 类型、泛型 trait——只需要跳过它们**。这是"不要求代码 fit in Verus"的技术根据。

### 4.3 工程原则：让分析失败得响

```
✗ 遇到不认识的构造 → 悄悄跳过 → 静默漏掉一条 action
✓ 遇到不认识的构造 → 报出来 → 成为显式的 TCB 清单条目
```

---

## 5. log 买到了什么，没买到什么

### 5.1 两个机制，别混淆

```
α（抽象函数）   剥离实现细节    HashMap → Map，Vec → Seq，忽略缓存/索引/计数器
ghost log       解耦粒度        一次函数调用 ≠ 一个 action
```

"剥离实现细节"是 α 干的；log 干的是让"一个函数 = 一个 action"这个约束消失。

### 5.2 粒度解耦具体买到什么

tla-rs 现在的直接精化：

```rust
fn CAcceptorProcess1a(&mut self, inp: &CPacket) -> Vec<CPacket>
    ensures LAcceptorProcess1a(old(self)@, self@, inp@, sent@)
    //      ↑ 要求这个函数恰好构成【一个】 spec 转移
```

带 log 之后：

```rust
fn step(&mut self, m: Message) -> Result<()>
    ensures refines(self.log@)
    //      ↑ log 里可能多了两段，每段各自是一个转移
```

**新增两个能力：**

1. 一个函数可以闭合**多个** action
2. 一个函数可以**不闭合**任何 action（只追加 entry，由调用者闭合）

第 2 条是关键。真实代码的结构是：

```
step()
  └ become_follower(m.term, INVALID_ID)     ← 改状态，但不是一个完整 action
       └ reset(term)                        ← 也改状态
  ...
  match m.get_msg_type() { MsgRequestVote => { ... 才闭合 } }
```

三层都改状态，**只有最上层知道 action 边界在哪**。直接精化表达不了这个（`ensures` 只关联 `old(self)` 和 `self` 两个点）；带 log 可以。

tla-rs 的 `skip_functions` 里那些"transpiler 处理不了"的函数，大概率就撞在这上面。

### 5.3 为什么控制逻辑不需要进 log

```
guard 的「可求值性」   来自 log      guard 是抽象状态上的谓词，
                                    抽象状态 = replay(log)，所以能算
guard 的「真值证明」   来自代码      Verus 在那个代码点上有路径条件
                       或来自分析    ③a 的符号执行算路径条件
```

refinement 义务的三块里，`update` 和 `sent` 是机械的，只有 guard 需要推理，而推理的材料是：

1. 代码点上的路径条件
2. 耦合不变量 `α(self) == replay(log)`，把 `self.*` 翻译成 `replay(log).*`

**实践负担**：调用链上每一层 helper 的 `ensures` 必须够强，把事实带到 guard 求值点。见 §6.4 的实测案例。

### 5.4 log 没买到什么

| 优化类型 | log 解放了吗 | 靠谁 |
|---|---|---|
| 函数拆分/合并/内联 | ✓ | log |
| 控制流重构、早返回、helper 调用链 | ✓ | log |
| 循环里做 N 个逻辑动作 | ✓ | log |
| 辅助状态（缓存、索引、计数器、批处理缓冲） | ✓ | α |
| 数据结构替换（HashMap ↔ Map） | 部分 | α，需桥引理 |
| Verus 门槛（unsafe / async / trait object / 第三方 crate） | **✗** | 与 log 无关 |
| 改变抽象行为的优化（批处理改变原子性） | **✗** | spec 必须允许 |
| 让 α 不再是当前状态函数的优化 | **✗** | 需预言/历史变量 |

最后一行的典型例子是 etcd/raft 的 `Ready` 模式：状态在内存里改了，但持久化和发送都在 `step()` 之外由调用方完成。`step()` 结束时的具体状态不对应任何 spec 状态。这时要么把 `Ready`/`advance` 也建进 spec，要么引入预言变量。

---

## 6. 实测证据

对象：`github.com/tikv/raft-rs` @ `ad13f3d`。

**注意范围**：这是 TiKV 使用的**共识核心 crate**，不是 TiKV 数据库。README 自述 "core Consensus Module only... you will need to build your own Log, State Machine and Transport"。所以下面的数字是**最好情况**——它被刻意设计成 I/O 外置的纯状态机。

### 6.1 插桩成本

```
ir_trace.rs                      90 行
step() 包装器 + α 快照函数        ~50 行
协议逻辑改动                      0 行
运行                             raft-rs 自带 200 个集成测试，一行未改，全绿
产出                             62,373 条 IR 记录
```

关键技巧：`step()` 是唯一消息入口，`send()` 推进 `self.msgs`（一个累积的 Vec），所以"这次 action 发了什么" = 调用前后的水位差，**不需要在 `send()` 里插桩**。

### 6.2 抽象充分性

标记 6 个标量字段：`term, vote, role, leader_id, lead_transferee, pending_conf_index`。
**故意不标** `raft_log`（横跨 `Storage` trait + `unstable`）、定时器、配置项。

```
不同的 (输入, 前状态) 组合        24,290
├─ 完全确定（状态+输出唯一）      23,780   97.9%
├─ 只有输出消息不确定                468    1.9%
└─ 状态也不确定                       42    0.2%

只看选举相关消息:  后状态唯一 99.8%，状态+输出都唯一 99.3%
```

剩余不确定性集中在 `MsgAppendResponse`——正是故意没标的日志/进度状态，且主要影响"发几条 `MsgAppend`"，不影响标记状态。

### 6.3 契约 ② 的有效性

```
raft.rs 里对 term/vote/state/leader_id 的直接赋值   17 处
标注 3 个 action 后，漏标                          16 处，全部命中
工具                                               正则表达式
```

漏标的每一处都是模型里缺失的 action（`reset()`、`become_candidate()`、`become_leader()` 等）。

### 6.4 契约 ③ 的有效性 —— 以及一个被抓到的真实缺陷

把 raft.rs:1540 的 `can_vote` 一字不改抄下来当 guard，对着 62K 条记录验：

```
在 action 入口的前状态上求值   →  362 次授予里 271 次满足，91 次不满足  →  25.1% 不健全
在 action 出口的后状态上求值   →  362/362 全满足
```

根因：`step()` 在判断 `can_vote` 之前，已因 `m.term > self.term` 执行了
`become_follower(m.term, INVALID_ID)` → `reset(term)`，把 `vote`/`leader_id` 清零。
**guard 读的是 action 内部的中间状态，不是入口状态**，两者隔了 75 行、三层调用。

修复后（280 行 syn 提取器，符号执行 + 代入）：

```
301 次 MsgRequestVote 授予，301/301 被 guard 覆盖   →   0% 不健全
```

**这条实测有两个含义：**

1. 离开代码现场手抄 guard 会系统性出错（25%），必须靠符号执行代入或就地标注
2. 现成的测试套件就是有效的验收集，一次跑完（0.36 秒）就能定位到具体的设计缺陷

### 6.5 过近似的松弛度

丢掉 `log_ok`（引用未标记的 `raft_log`）之后：

```
静态 guard 允许授予     429 次
其中实现实际拒绝了       65 次   →   15.2%
```

健全（模型行为 ⊇ 实现行为），但这是虚假反例的预算。

### 6.6 切片规模 —— 为什么"不要求 Verus 可验证"能成立

```
                       整个 raft.rs      状态+消息切片
行数                    2,966             289  (9.5%)
迭代器链                  154               1
闭包                      103              17
unwrap/expect/panic       202               0
slog 宏                    87               1
```

**154 个迭代器链里只有 1 个落在切片内，202 个 unwrap 一个都没有。**

原因：它们全都不碰协议状态——在日志操作、进度追踪、批处理、日志输出里。按"读写标记字段 + 收发消息"切片，天然把它们排除了。

（若把 `raft_log` 也标记进来，切片从 289 行涨到约 2,870 行，因为要拉进整个 `raft_log.rs`(1,904) + `log_unstable.rs`(556)。）

### 6.7 raft-rs 的 Verus 可验证性（作为对照）

如果走 ③c（Verus 全证）这条路，需要处理：

```
好消息   1 处真 unsafe（quorum/majority.rs 的 MaybeUninit 栈数组技巧，可直接删）
         2 处 dyn、1 个 Arc、1 个 RwLock（后两者只在测试用的 MemStorage 里）
         核心是单线程 &mut self
坏消息   Message 由 protobuf 在 build 时生成，77 个字段，两套 codec
         Raft<T: Storage> 泛型于用户实现的 I/O trait
         日志状态横跨 store(trait, 可失败) + unstable(Vec + offset)
         154 迭代器 + 103 闭包 + 202 panic 点 + 87 日志宏 + getset 派生宏
```

**结论：走 ③c 是移植不是标注。走 ③a + ③b 则完全不需要碰这些。**

---

## 7. 与现有工作的位置

| 工作 | spec 从哪来 | 对齐怎么保证 | 规模/代价 |
|---|---|---|---|
| **Specula**（arXiv 2607.25333, 2026-07） | LLM agent 生成 | trace validation（动态） | 48 系统 / 7 语言 / 249 bug；$19–168 每系统 |
| **Ellsberg**（NSDI'25） | 人手写 | 运行时黑盒检查消息 | 3 个 DPI / 10 个已知 bug + 1 新；p99 +10.7% |
| **Trace validation**（SEFM'24） | 人手写 | trace validation（动态） | 5 个系统 |
| **IronFleet**（SOSP'15） | 人手写 | 全 refinement 证明 | ~4 人年（IronRSL + IronKV） |
| **vMVCC**（OSDI'23） | 人手写 | Coq + Iris/Perennial | 827 行 Go / 11,117 行 Coq = 13.4:1 |
| **Lion** | — | Verus，活性 | 3.4K 可验代码 / 39.6K 证明 = 11.7:1 |
| **本方案** | **人手写** | **log 层证明 + P 逐条 discharge** | 待测 |

### 7.1 相对 Specula 的差异

Specula 自己承认的两条：

- 48 个系统**全部**需要修模型；错误分布：模型 60.5% / 插桩 22.2% / 不变量 17.3%
- "A model can remain **inconsistent with the implementation in ways we did not catch**, and a bug that depends on such a gap can remain undetected"

后果：**它的阴性结果是空洞的**——model checking 通过，可能只是因为模型漏了那个 action。进入复现阶段的违反里只有 47.5% 是真 bug。

本方案的 guard 是过近似（`behaviors(impl) ⊆ behaviors(model)`），所以：

```
模型满足不变量  ⟹  实现在有界范围内确实满足        ← 阴性结果有意义
模型违反不变量  ⟹  实现【不一定】违反              ← 假警报照样有，需要复现过滤
```

**优势在阴性侧，不在阳性侧。** 而且 guard 放得越松，假警报越多——这一点不能吹。

### 7.2 相对 IronFleet / vMVCC 的差异

它们要求实现为可验证而写。Ellsberg 对这类工作的批评：

> "to ensure that refinement proof generation and checking is feasible, they need to **limit how DPI code is written, what libraries are used, and how the code is optimized**"

ghost log 松开的是**结构性**约束（函数边界、控制流组织），松不开 Verus 本身的约束。如果走 ③a+③b，则连 Verus 约束也不需要。

---

## 8. 能声称什么 / 不能声称什么

**能：**

> 我们证明了：任何满足 P 的 log 都精化给定的 TLA spec。
> P 的 ①② 由静态分析强制（CI 卡住，漏标即失败），③ 由静态分析 + 运行时断言双重覆盖。
> 因此对任意可解析、可运行的 Rust 实现，都能得到一个**与代码不漂移**的 TLA 模型，
> 其上的有界模型检查结果对实现有意义。

**不能：**

- 实现完全正确（③ 不是全路径证明，除非走 ③c）
- 模型覆盖未标记的状态。**具体后果**：Raft 三条最有价值的不变量——Log Matching、Leader Completeness、State Machine Safety——全都依赖日志。只标标量的话，能查的只有 Election Safety。
- 抽象选对了。`α(self) == replay(log)` 证的是"log 忠实反映**被标记的状态**"，不证明标记对了字段。标错了一切照样验过，只是模型没用。

**关于最后一条**，可以借用 Specula 的 invariant-guided 做法作为方法论答案：**从要检查的不变量出发反推该标什么字段**，每个被标记的字段都能说出它服务于哪条不变量。这不能把缺口变成定理，但把"凭直觉"变成"有依据"。

---

## 9. 未定项

### 9.1 目标实现是哪个 —— 决定这是新项目还是 transpiler 的一个特性

```
tla-rs 自己生成的代码    已有直接 refinement 证明，log 的增量是"支持多 action 函数"
                        → transpiler 的能力扩展

新写一份 Verus 实现       = IronFleet 的处境（~4 人年）
                        → 增量要靠粒度解耦 + LLM 起草 + 复用 transpiler

已有实现（raft-rs 等）    不是 Verus 代码（见 §6.7）
                        → 只能走 ③a + ③b，得到"分析 + 检查"而非"证明"强度
```

### 9.2 spec 抽象到什么层次

```
spec ≈ impl（tla-rs 现状）    refinement 便宜，但也证不出什么
spec 真抽象（Ongaro 那种）     refinement 在做真活，但要跨集合桥、整数语义、protobuf
```

log 不改变这个鸿沟的大小，只改变鸿沟能不能被表达。

---

## 10. 明确推迟的部分

**重排（reordering）**

设想中 log entry 可按规则交换顺序再聚合成 action。这对应 **Lipton 归约 / mover 理论**，工具先例是 CIVL 和 Armada（PLDI'20）。

**当前不做**，因为 raft-rs 核心是单线程逐消息处理（`step()` 唯一入口、`send()` 唯一出口），log 天然就是 action 顺序。

需要重排的情形：多线程并发处理请求、批处理/流水线、后台任务与请求处理交织、异步暂存（如 `Ready` 模式）。

真要做，需要四样：

1. 每条 entry 带**读写 footprint**（只记"改了什么"不够——guard 读状态，交换会改变 guard 求值的状态）
2. 交换律引理（关于抽象状态，与协议无关，证一次全复用）
3. 精确的分段规则（一个 recv 多个 send？无 send？嵌套 recv？自发动作？）
4. **构造性**地写出 `reorder` ghost 函数（存在量词在 Verus 里难证）

另注：重排后的 log 不必是代码的合法执行，只需是 spec 的合法行为；但必须保持最终抽象状态、以及可观测的消息发送顺序（若 spec 假设网络保序）。

---

## 11. 下一步

**优先级 1：把 `step() → become_follower() → reset()` 这条链的 `requires/ensures` 具体写出来。**

这是"一个函数不闭合 action"的最小完整例子——三层都改状态、只有最上层知道边界。写出来之后，§3.4 的归纳不变量能不能在中途维持住，就有答案了。

**优先级 2：P 的 ① 条（良构规则）具体化。**

三条里唯一还没试过的。边界规则定不清楚，②③ 都会跟着松。需要定死：嵌套调用、自发动作（tick/超时/客户端请求）、一段多个 send、一段无 send。

**优先级 3：把 §4.3 的"失败得响"落实到提取器里。**

现在丢弃 Opaque 合取项是静默的（输出只有一行"N 个合取项被丢弃"），应该逐条列出，成为 TCB 清单。

---

## 实验复现

本文档中的数字来自以下实验（代码在会话 scratchpad）：

```
raft-rs/src/ir_trace.rs          ghost log 记录器（90 行）
raft-rs/src/raft.rs              step() 包装器 + α 快照（~50 行，协议逻辑未改）
extractor/src/main.rs            syn 符号执行提取器（280 行）
analyze_ir.py                    确定性检验
analyze2.py                      状态 vs 输出的非确定性分层
analyze3.py                      差分 vs 赋值
difftest.py                      guard 差分测试（25.1% → 0% 那个）
collect_annotations.py           //@ 标注收集 + 验收
assemble.py                      IR 组装 + TLA 打印
```

复现：

```bash
git clone --depth 1 https://github.com/tikv/raft-rs.git    # @ ad13f3d
# 应用 ir_trace.rs 和 step() 包装
IR_TRACE=/tmp/ir.jsonl cargo test --package harness         # 200 tests, 62,373 records
python3 analyze_ir.py /tmp/ir.jsonl
cargo run -q -- ../raft-rs/src/raft.rs                      # 提取器
```

---

## 参考

- Specula: Scaling formal specifications for autonomous model checking of system code. arXiv:2607.25333, 2026.
- Ding et al. Runtime Protocol Refinement Checking for Distributed Protocol Implementations. NSDI'25.
- Cirstea, Kuppe, Loillier, Merz. Validating Traces of Distributed Programs Against TLA+ Specifications. SEFM'24. arXiv:2404.16075.
- Hawblitzel et al. IronFleet: Proving Practical Distributed Systems Correct. SOSP'15.
- Chang et al. Verifying vMVCC, a high-performance transaction library using MVCC. OSDI'23.
- Hance et al. Storage Systems are Distributed Systems (So Verify Them That Way!). OSDI'20.
- Lipton. Reduction: A Method of Proving Properties of Parallel Programs. CACM 1975.
- Lorch et al. Armada: Low-effort verification of high-performance concurrent programs. PLDI'20.
- Lion: Modular Liveness Verification of an Asynchronous Runtime for Rust.（本地：`~/Documents/Lion Paper`）
