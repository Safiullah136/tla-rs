# 直接精化的失效模式：真实实现偏离 spec 的八类 pattern

> 调研文档，2026-08-25（更新 2026-08-26：窗口原理、deposit_settle 标本）
> 机器验证的证据基底：`src/examples/deposit/`（27 项）、`src/examples/deposit_batch/`
> （28 项）、`src/examples/deposit_settle/`（37 项，显式 swap）
> 相关：`ghost-log-refinement-design.md`（方法设计）、`ghost-log-refinement-roadmap.md`（路线图）

---

## 0. 问题与结论

**问题**：真实实现（etcd/raft、TiKV raft-rs、ZooKeeper、IronRSL 等）里，代码与原子 spec
不符、导致"直接精化"（选抽象函数 α + 逐函数 per-call ensures）不可行或极其昂贵的 pattern
有哪些？

**结论**：常见 pattern 可归为八类；用 Abadi–Lamport（history/prophecy 变量的必要性，1991）
与 Lipton（mover/交换，1975）的语言收束，八类全部落入**三种原料的缺失**——history、
prophecy、mover。直接精化对每一处缺失都要就地手补一次；ghost log 把三种原料一次性建制化
（log 本身 = history 变量，Close 时刻贴标签 = prophecy 的推迟解决，组标签 + 可交换词汇 +
串行化定理 = mover）。这是"没有让难的部分变简单，而是让它变成唯一剩下的部分"在调研层面的
证据。

**直接精化的判据**（本文反复使用）：per-call ensures 的表达力是"关联本次调用的进出两点"。
它成立当且仅当**每次调用的返回点都落在某个动作边界上**（调用边界 ⊇ 动作边界）。所有八类
pattern 都是对这个条件的破坏方式。

**"诚实 α"约束**：抽象函数可以对**私有状态**撒谎（回拨，rewind），但不得谎报**已观测的
效果**——已上线的消息、已刻盘的字。谎报 I/O 历史的"精化"什么也没证明。
`examples/deposit/no_direct.rs` 把这一约束下的 α 不存在性证成了机器检查的定理。

**窗口原理**（模式一、二、三、八的公共根，动态形式的判据）：一个 action 拆到多个 fn，
就存在"开工到收尾"之间**横跨 return 的窗口**；窗口期间控制权在调用方手里，插入什么由
外部环境（事件循环、定时器、网络）决定，库管不着——所以**交替不是可能性，是输入空间的
一部分**。单线程救不了它：单线程只保证一次调用内部无交替（嵌套 helper 链因此安全），
拆跨调用后交替只是从指令级放粗到调用级。实现完全可以防御性地消灭窗口（如 settle 前先
flush），但那要上缴调度自由度（模块所有权、批量节奏、I/O 上下文）——真实系统不付这个
代价，所以窗口常开。单线程世界的精确刻画：**动作在 impl 中原子 ⟺ 其全部效果被单次顶层
调用包住**（即 `fully_closed` 出口纪律）。窗口里插进什么，决定需要哪级机器：

| 窗口内容 | 标本 | 所需机器 |
|---|---|---|
| 空（调用方恰好没插） | `deposit` | 开放段 |
| 同类动作，互相可交换 | `deposit_batch` | 组标签 + 因子化（零 swap） |
| 异类动作，不可交换 | `deposit_settle` | mover 表 + 显式 swap + 数据锁序 |

由此精化证明获得最凝练的读法：**证明的内容是原子性的恢复**——impl 确实放弃了原子性
（性能的让步），log 证明该非原子执行等价于某个原子执行（对使用者的承诺）——即调用级
交替上的线性化。

---

## 1. 八类失效 pattern

### 模式一：效果推迟 / 计算与执行的所有权拆分

**现象**：效果不在计算它的地方发生。库算出"该持久化什么、该发什么"，宿主（应用）在自己
选择的时机执行。

**实例**：
- etcd/raft 与 raft-rs 的 `Ready`/`Advance` 循环：`step()` 只改内存并把响应**攒在
  `r.msgs`**；`Ready()` 交货；应用落盘、发送；`Advance()` 结账。spec 的一步
  `LFollowerAppendEntries`（更新 ∧ 持久化 ∧ 回响应）散在五次跨库/应用边界的调用里。
- 一切 callback / 队列驱动的协议库。

**撞墙**：返回点卡在半步中间。三个 ensures 候选全为假（"没走步"——状态变了；"走完一步"
——效果没齐；"半步"——spec 无此词汇）。若被拆的效果全部私有，回拨 α 尚可救
（`examples/deposit/direct_deferred.rs`，机器验证）；一旦有**可观测输出**已在第一次调用
出门，任何诚实 α 无处可映（`examples/deposit/no_direct.rs`，机器验证的不存在性）。

**log 的接法**：开放段跨调用背账，Close 时结算。✅ 现有机制
（`examples/deposit/bank.rs`）。

### 模式二：持久化次序约束（WAL-before-ack、group commit）

**现象**：spec 里"改状态 ∧ 回响应"原子；实现必须先落盘再应答（先承诺后失忆是协议错误），
且为摊销 fsync 把 N 个客户端的落盘点合并成一次 group commit——命令 i 的应答发生在由命令
j 触发的那次 fsync 回调里。

**实例**：一切数据库的 WAL；Raft HardState 落盘先于 VoteResponse/AppendResponse；etcd
批量 fsync；InnoDB group commit。

**撞墙**：W1 变体，且比消息更硬——"已刻盘、未应答"是长命中间态，**崩溃恢复是能对质的真
观察者**：盘上的字拨不回。外加归属错乱（应答挂在别人触发的调用里）。

**log 的接法**：开放段 + 组标签（group commit 正是 `deposit_batch` 的 flush 形态）。✅

### 模式三：批量 + 流水线

**现象**：一次调用处理 N 条（N 由运行时数据决定），且上一批收尾与下一批开头重叠。攒批的
目的就是让阶段重叠——批量必然带来交错。

**实例**：`Ready.CommittedEntries` 批量交付（`MaxCommittedSizePerReady` 强制分批）；一条
AppendEntries 报文携带 N 个 entry；TiKV raftstore 的 pipelined apply / async-io。

**撞墙**：
- **arity 可变**：固定 N 的析取合同（每 arity 一个析取支 + k−1 个 ∃ 中间态）在 N 数据
  依赖时成为无限析取——语法上不可能。逃生口是 star 闭包谓词（递归"走若干步"），但端详其
  形状：初始状态 + 动作序列 + 逐步折叠 + ∃ 中间状态链——**这就是 replay + is_behavior**。
  为表达可变 arity，直接精化被迫手搓一个私有 trace 对象：证明时 loop invariant 要携带
  ghost 状态链（= 手工维护的 log），消费时每个下游重新归纳，且它依然只救"N 步完整落在
  一次调用内"的情形。
- **交错**：多笔债在飞时回拨方向无一致选择；批里的动作跨调用开头/结尾时，star 链的头尾
  不在本调用的 old/new 上。

**log 的接法**：Close 逐条记，arity 不出现在任何机制里；组标签 + 可交换词汇 + 串行化
定理处理交错。✅ `examples/deposit_batch/`（28 项验证，含串行化定理）。

### 模式四：信息销毁（snapshot / compaction / GC）

**现象**：**实现忘掉 spec 记得的东西**。spec 的日志无界完整；实现截断日志、只留
snapshot + 尾巴；会话表、去重表定期清理；LSM compaction 丢弃旧版本。

**实例**：Raft log compaction + InstallSnapshot；RSL 的 log truncation point（本仓库
`CRemoveVotesBeforeLogTruncationPoint`）；RocksDB compaction。

**撞墙**：教科书级的 **history 变量缺失**。α 是当前具体状态的函数，而 spec 状态的一部分
（完整日志前缀）已被实现**故意销毁**——α 变不出被删掉的信息。直接精化必须外挂 ghost
保留区，每个销毁点手加一次。

**log 的接法**：天生免疫——log 就是那个 ghost 保留区：被截断的历史在已闭合前缀里原样
存着。"log = 系统化的 history 变量"最直接的兑现。✅

### 模式五：决策晚到（late choice / 线性化点依赖未来）

**现象**：spec 的一步包含一个非确定选择，实现到很晚才知道选了什么。

**实例**：并发队列的线性化点依赖未来（Herlihy–Wing queue 是经典反例）；共识里"哪个提案
最终提交"由未来到达的 quorum 决定；选举平票由后续消息裁决。

**撞墙**：需要 **prophecy 变量**——Abadi–Lamport 证明没有它 refinement mapping 可以不存
在；Iris 后来把 prophecy 机器化，正因为绕不过。α 作为当前状态的函数被迫提前押注，押错的
执行分支上精化为假。

**log 的接法**：**标签在 Close 时刻才贴**——动作是什么、参数是什么，等信息到齐再宣布；
段开放期正是"预言尚未揭晓"的窗口。✅ log 设计里最不显眼却最深的一手。

### 模式六：投机执行 + 回滚

**现象**：实现乐观地先干，验证失败再撤销。spec 没有"撤销"动作——投机路径上的状态不在
任何 spec 行为上。

**实例**：乐观锁重试环；投机 apply（冲突则回滚）；ghost log 契约①里 no-op 组的 opener
回滚是其最小形态。

**撞墙**：W1 变体——投机中间态 spec 不认；α 需把投机藏掉，投机若有**可观测副作用**则
藏不掉。

**log 的接法**：干净撤销的场合由 no-op 组回滚覆盖 ✅；有可观测副作用的投机属于尚未覆盖
的推迟项 ⚠️。

### 模式七：消息层错位（合并 / 捎带 / 重传 / 会话去重）

**现象**：spec 的"发送"与线上报文不一一对应。心跳捎带 commit index（一条报文承载两个
spec 动作的输出）；重传（一个 spec 发送出现 N 次）；会话去重（客户端重试在 spec 里从未
存在，实现靠 reply cache 过滤）。

**实例**：Raft heartbeat 捎带；应用层重传；**IronRSL 的 reply cache**（本仓库）。

**撞墙**：α 的网络耦合必须做**商映射**（线上历史除以合并/重复等价关系），每种优化一套
商——合同能写但极脆，优化一换全部重来。

**log 的接法**：Send entry 记**语义消息**而非线报文（插桩点选在语义发送处）；线上层的
合并/重传交给网络模型（spec 网络本就允许丢失/重复）。✅ 部分靠机制、部分靠插桩规范。

### 模式八：读路径旁路（ReadIndex / lease read）

**现象**：读请求不走日志。ReadIndex：记下当前 commit → 等 applied 追上 → 从状态机答复
——一个"读动作"横跨三个阶段、任意多次调用。lease read 进一步依赖时钟。

**实例**：etcd ReadIndex 与 lease read；TiKV local read。

**撞墙**：跨调用（W1）+ guard 为"applied ≥ 记下的 index"（幸而单调，稳定性良性）；
lease 引入 spec 之外的**时间假设**——已越出安全性精化的边界。

**log 的接法**：ReadIndex 形态开放段可背 ✅；lease 的时钟公理是任何精化方法都要额外引入
的，不是 log 独有的债 ⚠️。

---

## 2. 理论收束：八个模式，三种原料

Abadi–Lamport（1991）：精化映射的存在性一般需要补 history 变量 + prophecy 变量；
Lipton（1975）补第三样：mover（交换）处理交错。八类全部落入三格，而 log 的三个机构恰好
一格一个：

| 缺的原料 | 覆盖的模式 | 直接精化的补法 | log 的对应机构 |
|---|---|---|---|
| **history**（过去被忘掉/跨调用） | 一、二、四、六 | 每处手加 ghost 簿记 | 开放段 + 已闭合前缀（log 本身） |
| **prophecy**（未来才揭晓） | 五 | prophecy 变量（出名地难用） | 标签 Close 时刻才贴 |
| **mover**（交错需串行化） | 三、八 | 每实现重做线性化证明 | 组标签 + 可交换词汇 + 串行化定理 |

（模式七是 α 的网络商映射，由插桩规范吸收。）

反复出现的一个结构：**直接精化每次想活下来，都被迫长出 log 的某个器官**——
跨调用场景手加的 ghost 簿记 = 开放段的摘要（seg_state/seg_sends/seg_trigger）；
回拨 α 借用的 `pending` = 实现碰巧自带的 history 变量；
可变 arity 逼出的 star 谓词 + ghost 状态链 = replay + 边界迹。
区别只在这些器官是每处各搓一个的私产，还是一次建成、带定理库、可降档到运行时校验
（③a/③b）的公共设施。

---

## 3. 机器验证的证据基底

### 3.1 `src/examples/deposit/`——单飞谱系（27 项验证）

一个原子动作 `LDeposit(v) = v>0 ∧ balance'=balance+v ∧ sent'=sent+[Intent(v),Receipt(v)]`
（两条消息原子发出），四档谱系：

| 档 | 实现形状 | 直接精化 | 文件 |
|---|---|---|---|
| A | 全部效果一次调用 | ✅ 朴素 α，一行 ensures | `direct.rs` |
| B′ | 私有写拆开、消息不拆 | ✅ 回拨 α（私有状态可撒谎） | `direct_deferred.rs` |
| B | 可观测输出拆到两次调用 | ❌ 任何诚实 α 均不存在（已证） | `bank.rs` + `no_direct.rs` |
| — | 同 B，ghost log 认证 | ✅ | `bank.rs` |

核心定理 `no_direct::theorem_mid_state_has_no_abstraction`：spec 的任何可达状态的发射
历史都不以孤 Intent 结尾，故 `deposit` 返回点（发射史以孤 Intent 结尾）在诚实 α 下无处
可映——而同一时刻 `log_inv` 照常成立（log 是簿记不是抽象：开放段"持有"孤 Intent 而不
宣称任何 spec 状态包含它）。

**分界线**：直接精化的生死不在"动作拆没拆"，在"**可观测输出**拆没拆"——内部状态拨得回，
泼出去的消息拨不回。

### 3.2 `src/examples/deposit_batch/`——交错扩展（28 项验证）

模式三的解，三个协同扩展：
1. **网络改 multiset**（批量跨动作重排发射顺序，Seq 网络连最终状态都精化不了；TLA 网络
   本就是集合）；
2. **组标签 + 增量化 entry**（`Add(g, δ)` 而非绝对值——绝对值烘进别组效果；可交换性是
   词汇表设计出来的，不是事后证明的）；段 = 组投影，不再要求连续；
3. **串行化定理**：真实 log 一字不动（它是 ③b 校验的对象），"交换"在幽灵侧打包为擦除
   因子化 `lemma_erase_facts`（总账 = 去掉 g 的账 ⊕ g 的净效果——等价于相邻交换把该组
   冒泡到末尾，一次归纳顶掉平方级交换）；`theorem_log_refines` 每步剥一个闭合组、递归、
   把剥出的组接成一个原子步。串行化后的 log 从未实体化——直接以因子化事实拼出
   `LDeposit(replay(sub), replay(log), v)`。

**负担分布实测**：实现层新增 = 组号簿记（注解非证明）+ flush 的 loop invariant；每组的
闭合义务与单飞版持平（`lemma_push_close` 一次调用 + 三个前提）。log 层一次性付 5 条擦除/
因子化引理 + 串行化定理，对实现全盲。

**诚实边界**：该标本中所有 entry 对无条件可交换（int 增量 + multiset 插入）、guard
（v>0）与状态无关。协议级版本要补两样：**条件交换**（脚印不相交、按 key 的 map 增量——
边条件多数由 SMT 自动放行）与 **guard 稳定性**（rely-guarantee：guard 在别组效果干扰下
保持成立，如 quorum 计数单调只增——Raft 的关键 guard 大多单调：term、commit、applied、
match，这是该协议对交错友好的深层原因）。这是交错情形下实现层唯一的实质新负担，预估为
常数因子（×1.5–2），非数量级。

### 3.3 `src/examples/deposit_settle/`——显式 swap（37 项验证）

模式"条件串行化"的硬半边落地。spec 增加一个动作：`LSettle`——划走全部余额并清零（商户
结算，read-and-clear：现实同类还有收银机日终清点、统计计数器翻转、read-to-clear 寄存器、
缓冲区 drain）。`balance := 0` 是**绝对写**：`[存5;结算]` 划走 5、`[结算;存5]` 划走 0——
效果层不可交换，且不可被任何词汇消化（读可以靠"把观察值记进 entry"驯服——settle 条目
确实记录了划走金额；**写不行**，换个位置执行结果就不同）。于是因子化捷径死亡
（`lemma_add_settle_no_commute` 实证），证明只能逐格挪动：

- **mover 表**（`lemma_apply_mover_commute`）：`Send`/`Close` 与一切可换；`Add`/`Settle`
  是非 mover，互不放行；
- **显式 swap 循环**（`lemma_mover_past_block`）：一个 mover 挪过一整块，每个归纳步一次
  相邻交换——前两个标本从未执行过的操作；
- **数据锁序**：串行次序由非 mover 的真实先后强制指定（Close 不再自由排序）；
  `settle_accurate` 把记录金额钉在条目真实位置的余额上，剥离时靠"mover 不动余额"换算到
  串行位置。

impl 跑典型赛跑：存款入账欠回执 → 结算把这笔钱连锅端走 → 回执事后补发；定理把它串行化
为"存款前、结算后"（唯一被数据允许的次序），回执被冒泡挪过结算块。反面教材同时成立：
一组的两个非 mover 骑跨一次结算 ⟹ 无合法串行化 ⟹ 方法正确拒绝——可交换世界没有可拒绝
的交错，这里有，这正是"条件串行化"标本的成色。该 log 层严格强于 batch 场景所需（多存款
+ 多结算任意交错通吃；Add↔Add 永不需要交换——被挪的只有 mover）。

### 3.4 关于"为什么不拆 spec"的质疑与回应

最强的标准质疑："这三个效果本来就不是瞬时发生的，拆成多个 action 更合理。"

**判据**：中间状态是**协议的接口**（外界观察并对其行动、有自己的正确性故事——如 2PC 的
prepare、Raft 的 committed-未-applied），还是**实现的战术**（延迟工件，客户端不应依赖）？
接口 → 拆分合法（commit | apply 这刀双方都认）；战术 → 拆分是把成本藏起来：spec 随实现
分叉（摊销全失）、实现状态渗入 spec（pending 缓冲区）、下游全部变贵（状态空间膨胀、不变
量重述、模型检查重做）、且**证明义务只是搬家**——客户端要的原子故事最终仍需一个细 spec →
原子 spec 的精化，其内容正是同一套 Lipton 归约。

**结构性回答**：spec 的粒度由协议语义决定，实现的粒度由工程决定，两者永远错位，且实现总
能切得比任何固定的 spec 粒度更细（异步 apply、响应队列、批量 fsync）。追着实现切 spec 是
无底的回归；log 的立场是在语义粒度**停刀**，剩余错位由开放段吸收。对 Raft 这个真实靶子，
质疑自动瓦解：原子 spec 是社区的 TLA spec——被模型检查过、安全证明挂在其上——不是我们
有资格重新设计的对象。

### 3.5 Raft 中的具体对照：AdvanceCommitIndex 与 Apply 流水线

以"客户端提交 Put(x=3)，成为日志第 7 条"走一遍 etcd 形态：

```
调用 1..k   step(AppendResponse)×N   库:更新 match_index
调用 k      step(...)                库:quorum 过 → committed = 7（纯内存,调用内含 ✅）
   ═══ 任意长的"已提交、未应用"窗口（协议接口状态,有自己的 lag 指标） ═══
调用 k+1    Ready()                  CommittedEntries = [5,6,7] 一批交给应用
调用 k+2    app: apply(5..7) + 逐条回客户端（真实 etcd 为异步 apply,再拆若干调用）
调用 k+3    Advance()
```

commit | apply 的切分合法（接口状态）且 spec 本来就这么分——但切完后三样错位仍在：
Apply 自身跨调用（apply 与 respond 的边界过不了接口判据，属非法刀）；批量 arity 可变
（一次 Ready 结清 N 个 Apply）；流水线交错（应用还在 apply [5..7]，库已把 commit 推到
9）。Apply(i) 的 guard "i ≤ commit_index" 单调稳定——guard 稳定性的良性实例。

---

## 4. 推迟项（诚实清单）

- **可观测副作用的投机执行**（模式六的硬半边）：现有 no-op 回滚只覆盖干净撤销。
- **lease read 的时钟假设**（模式八）：越出安全性精化，需显式时间公理（任何方法同此）。
- **条件交换：已交付一半**。显式 swap（逐对 mover + 冒泡 + 数据锁序）由 deposit_settle
  落地（§3.3）；剩下的另一半是**状态依赖的 guard**（如 withdraw 的 `balance ≥ v`：效果
  仍可交换、但合法串行化次序成为约束满足问题，需 rely-guarantee 式 guard 稳定性论证）——
  候选标本 deposit+withdraw；再其上是"状态依赖的观察"（余额回显：等式约束钉死次序）。
  分界线已钉死：**读可被记录驯服（转移为次序约束），写不能（必须 swap）**。
- **多线程指令级交错**：设计文档 §10 的大松弛，仍推迟。
