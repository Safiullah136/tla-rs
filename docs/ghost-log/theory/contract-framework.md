# Ghost-log 证明框架：从效果记录到合法动作段

设计日期：2026-10-13。本版从我们的两大证明义务出发，定义具体 contract 及组合定理。它是后续 proof 重构的目标设计，公式和接口为数学／Verus 风格伪代码。§8 的小实验已验证核心组合定理及三个 pattern 的简化实例；设计与代码的对应和差异集中列在该节，生产 case study 的 proof 尚未迁移。§9 给出并发步骤和按需跨步骤证明的固定 contract；§10–12 说明已验证的单写者、多写者及行级锁实例。

**整条日志始终与实际代码保持耦合；每个区间关闭时，证明其中的效果构成合法动作段。公共定理将已闭合部分组合为 spec 执行。**

协议状态、执行进度和阶段均从日志派生，避免额外维护可独立更新的 ghost 状态。局部历史快照用于证明已有事实，权限凭据用于约束谁可以追加记录；二者都不能成为另一份业务状态来源。

框架用 contract 约定各部分需要保证什么：`Couple` 用谓词表达实现与日志的耦合要求，由相关函数作为不变式保持；`Exchange/Segment/Close` 用前提与结论约定交换、动作段及关闭证明。我们借鉴 Lion 的是“精确定义证明义务及其组合”的做法；对象和契约从 ghost-log 自己的证明过程推导。

## 1. 对象与总目标

框架使用以下对象：

| 对象 | 含义 |
|---|---|
| `c : C` | 实际代码状态，包括需要通过接口约束的不透明组件 |
| `H : Seq<E>` | 对象的共享效果日志；记录粒度和与真实执行的对应由契约规定，可以整段追加 |
| `boundaries(H) : Seq<int>` | 已认证的关闭位置，由 `H` 中的 `Close` 记录导出：0，以及每条 `Close` 之后的位置。不单独保存：日志是唯一的历史 |
| `Mark` 记录 | 宿主边界上的记录：交出一个 Ready 及其硬状态、宿主报告持久化、物理发送、压缩、安装、崩溃、恢复等。不改变状态、不属于任何动作段；落在已关闭的日志上时延长已关闭前缀。本文例子里的 `Tau` 段在核心库里就是这种记录 |
| `x : S` | 日志回放得到的协议状态，可以包含动作的部分更新 |
| `s : S` | 原子协议 spec 的状态 |

日志回放和 spec 使用同一个状态类型 `S`。`x` 和 `s` 只是两个状态值的名字：前者用于描述回放结果，后者用于描述对应的 spec 执行状态。固定本次验证的初态 `s0`，满足 `InitS(s0)`。回放可以更新其中的部分字段，因此 `x:S` 不意味着它已经通过完整的 spec 动作到达。动作合法性在区间关闭时证明。

实际数据布局、运行模式和不透明存储通过 `Couple(c,H)` 与日志关联。代码仍保存的信息可以通过 `view(c)` 提取；已经被压缩掉的历史则由日志提供依据，例如用过去的追加记录解释当前快照。

### 1.1 单个效果：是否允许、如何更新、哪些内容可观察

记 `e : E` 为一条效果记录，例如 `Persist(v)`、`SendAck(k)` 或 `Receive(m)`；`o : O` 为一次选定的外部观察，例如客户端收到一条消息。协议定义效果函数 `enabled/apply`；回放的观察使用 spec 的 `obsS`，这里以 `obsE` 记同一个函数：

```text
enabled : S × E → bool
apply   : S × E → S
obsE    : S     → Seq<O>
obsE(x) = obsS(x)
```

**`enabled(x,e)`：在效果状态 x 下，是否允许发生效果 e。** 它定义单条效果所需的条件。例如，发送 `Ack(k)` 要有对应的持久追加，接收消息要有此前发送的依据。它检查的是一个效果，不要求该效果已经构成完整的 spec action。

追加记录的实现函数必须为每条新事件建立这些条件，从而保持 `Valid`。将条件写进 `enabled`，本身还没有证明代码满足它。

当前代码的表示、运行模式和真实存储保证由 `Couple` 及组件契约约束；记录之间的历史来源关系由辅助历史谓词描述，见 §3。

**`apply(x,e)`：将效果 e 应用到 x 后，效果状态如何变化。** 例如 `Persist(v)` 追加逻辑数据，`SendAck(k)` 将消息加入发送集合，`Receive(m)` 追加接收记录。这是纯数学的状态更新，不执行真实磁盘写入或网络发送；实际操作与记录的对应由第一大 obligation 证明。

两者配合定义一个合法效果步骤：

```text
x --e--> x' 合法，当且仅当：
    enabled(x,e) ∧ x'=apply(x,e)
```

**`obsE(x)`：从回放状态 x 中提取截至此时的完整外部观察序列。** 它使用与 spec 相同的观察函数 `obsS`，不改变状态，也不产生新观察。如果选定观察是客户端接收消息，`obsE(x)` 就返回累计接收序列。实际发送可以改变发送集合，但在消息尚未交付时不增加接收观察。

观察数据保存在 `S` 中，由 `apply` 更新，`obsE` 只负责提取。效果模型必须满足：初始观察 `obsE(s0)=[]`，合法效果只能追加观察。也就是 `enabled(x,e)` 成立时，`obsE(x)` 是 `obsE(apply(x,e))` 的前缀。这里保留的是完整观察历史及其顺序，不只是最后一个输出。

### 1.2 整条日志：回放、合法性与观察

给定起始效果状态 `x`，日志 `H` 由多条效果组成。下面三个函数由上述基础定义派生：

```text
Replay : S × Seq<E> → S
Valid  : S × Seq<E> → bool
Obs    : Seq<E>     → Seq<O>
```

**`Replay(x,H)` 计算依次应用所有效果后的状态。** 空日志保持原态；追加一条记录时，先回放旧日志，再应用新效果：

```text
Replay(x,[])       = x
Replay(x,H ++ [e]) = apply(Replay(x,H),e)
```

**`Valid(x,H)` 检查每条效果在轮到它时是否被允许。** 它使用 `Replay` 得到该效果的前态，再检查 `enabled`：

```text
Valid(x,[])       = true
Valid(x,H ++ [e]) = Valid(x,H) ∧ enabled(Replay(x,H),e)
```

因此，回放算出一个状态，不等于执行合法。`Replay` 负责计算，`Valid` 负责检查这串效果能否按该顺序发生。

**`Obs(H)` 提取整条日志对应的观察。** 固定满足 `InitS(s0)` 的初始协议状态 `s0` 后：

```text
Obs(H) = obsE(Replay(s0,H))
```

即先回放日志，再读取回放状态中的完整观察序列。`obsE` 的输入是状态，`Obs` 的输入是日志。

（接口差异，2026-10-16 记）生产核心 `ghost_log_core` 的 `replay_from` 只折叠 `Set`：`Send`/`Recv` 记录不进回放状态，发送由 `seg_sends` 和 `Send` 记录本身单独投影。所以在核心里"回放相等"不蕴含"发送观察相等"；观察的 I/O 一侧由 §5.3 的输入/输出绑定义务（`wire_ok`、`sends_recorded`、`queue_ok_seq`）单独提供，见 §1.2 末尾与 §8.1。

### 1.3 一个例子

本例选择客户端接收作为观察，展示效果状态中的三个字段：逻辑序列 `L`、已发送消息集合 `sent`、累计接收序列 `received`。`Persist(v)` 表示已经确认的持久化效果。请求及真实存储成功的依据在此略去，实际证明仍需建立。

对于消息效果，定义为：

```text
enabled(x,SendAck(k)) = 1<=k<=len(x.L) ∧ Ack(k)∉x.sent
apply(x,SendAck(k))   = 将 Ack(k) 加入 x.sent，其他字段不变

enabled(x,Receive(m)) = m∈x.sent
apply(x,Receive(m))  = 将 m 追加到 x.received，其他字段不变

obsE(x) = x.received
```

从空状态开始，在对应请求及持久化成功已有依据的条件下：

| 新增效果 | 回放后的 `L` | 回放后的 `sent` | 回放后的 `received`，即当前观察 |
|---|---|---|---|
| 初始 | `[]` | `{}` | `[]` |
| `Persist(10)` | `[10]` | `{}` | `[]` |
| `SendAck(1)` | `[10]` | `{Ack(1)}` | `[]` |
| `Receive(Ack(1))` | `[10]` | `{Ack(1)}` | `[Ack(1)]` |

对这条日志，`Replay` 返回最后一行的效果状态；`Valid` 检查持久化、发送和接收各自的前提；`Obs` 返回 `[Ack(1)]`。

如果从空状态直接记录 `SendAck(1)`，`apply` 仍可计算“把 Ack 加入集合”的结果，但此时 `enabled` 为假，因此 `Valid` 为假。这条记录不能作为合法实际执行的解释。

### 1.4 spec 与总目标

spec 用 `InitS(s)` 定义初态，`NextS(s,a,s')` 定义合法动作，`obsS(s)` 提取截至状态 `s` 的完整观察序列。请求到达和消息交付等环境行为也由 spec 步骤描述。

将当前实际日志分为：

```text
H = F ++ U
F：已认证的闭合前缀
U：尚未闭合的尾部
```

关闭本身也是一条记录：效果类型 `E` 含 `Close`，它不改变状态、不产生观察、总是允许（`apply(x,Close)=x`，`enabled(x,Close)=true`）。关闭位置由日志导出：

```text
boundaries(H) = [0] ++ [ i+1 | H[i] = Close ]
```

它非空、以 0 开始、严格递增，各位置不超过 `len(H)`；这些是导出的事实，不是另行维护的条件。记 `b=boundaries(H).last()`，则 `F=H[..b]`，`U=H[b..]`。raft-rs 的 ghost log 正是这样做的：`Close` 和持久化标记都是日志记录，日志之外没有第二份历史。

（接口差异，2026-10-16 记）核心的 `last_boundary` 比上面的 `boundaries(H).last()` 多算一种情况：紧跟在边界上的 `Mark`（宿主边界的标记，如 raft-rs 交出的 `Ready`）延长闭合前缀，证书取的是 `Ready` 标记之前的前缀；只有 `Close` 的日志两者相同。

**"唯一的历史"指什么（2026-10-16 补，统一本文的用法）。** `H` 是节点对自己所作所为的一份*有认证的解释*，不是对每次写入的逐笔记录。它对代码的约束是下面四条义务，而不是"记录与实际效果逐条同序"：

1. *状态*：在约定的访问边界保持 `Couple(c,H)`；直接表示时可以是 `Replay(s0,H)=view(c)`，细粒度并发则由各持有者恢复受保护部分的对应关系（§3、§12）。是否要求日志全部闭合，由接口规定（§5.3）。记录时机需要证明符合这些边界和观察契约：raft-rs 边执行边记，Mako 在调用末尾一次性写入整组记录再证形状，kad 的路由表维护由下一个碰表的入口补记成段（`catch_up`，§8.1 的“事后补记”）。
2. *输出*：代码实际发出的每条消息都是日志里的一条 `Send`，内容按消息视图相等（raft-rs `wire_ok`、Mako `sends_recorded`、kad `queue_ok_seq`）。方向只有这一个：日志可以记下没有实际发出的 `Send`（Mako 的 batch 给每个分量各记一条应答，上线的只有最后一条），组合定理的 causal 前提只要求"实际到达的 ⊆ 已记录的"，多记的永远不会被投递。
3. *输入*：代码消费的每条消息都是它所在段的 `Recv`（或 `Close` label 里的载荷），内容按消息视图相等（KG2 一类的入站公理给出）。
4. *中间状态*：batch 展开产生的逻辑中间状态、多记的 `Send` 都是解释的一部分，不承诺在代码里逐一发生。

§3 的"普通事件记录实际效果"应按这四条读：参数与内容的精确性落在 2、3 上，状态的精确性落在 1 上，顺序只在段的粒度上有意义。

初始 `H=[]`，`boundaries([])=[0]`。履行 `Close` 的 contract 后，向 `H` 追加一条 `Close` 记录，`boundaries` 随之多出一个位置。普通效果记录不是 `Close`，追加它们不改变边界。

我们的目标是：整条日志 `H` 忠实描述当前代码的协议相关状态与效果；已闭合前缀 `F` 可以组织为合法的 spec 执行，在完整动作段的边界建立状态对应，并保持观察一致。若该 spec 执行的终态为 `s`，则：

```text
Obs(F) = obsS(s)
```

开放尾部 `U` 可以包含半完成动作。它仍须保持代码耦合和局部效果条件，在关闭时证明动作合法；基础框架不要求为每个开放尾部补出一个完整的 spec 执行。

这项结论对应的是 `F`。如何在对外交互、恢复等约定边界连接整个当前执行，由边界 contract 规定，见 §5。

## 2. 两大 obligation 及其 contract

```text
实际代码状态 c
    │ ① 忠实记录与状态耦合
    ▼
整条实际日志 H = F ++ U
    │ ② 关闭区间时证明动作合法，组合已闭合部分
    ▼
F 对应的合法 spec 执行
```

两层对应的参数都是日志与相应的状态：

```text
Couple      : C × Seq<E> → bool
MatchesSpec : Seq<E> × S → bool
```

`Couple(c,H)` 由具体实现定义，描述 impl 状态与日志的关系；`MatchesSpec(H,s)` 统一定义为 `Replay(s0,H)=s`。下面先分别说明两大 obligation 如何建立和保持耦合与闭合部分的合法性，再在 §5 将两者组成实现函数共同保持的 `Inv`。

基础接口如下：

| Contract | 要证明什么 |
|---|---|
| `Couple` | 实现状态与整条实际日志对应，由相关函数共同保持 |
| `Exchange` | 满足可交换条件的相邻事件，交换后仍合法且回放结果相同 |
| `Segment` | 完整效果段对应一个合法 spec 动作或停顿 |
| `Close` | 用分段证据（需要时加交换证据）关闭当前开放尾部，追加一条 `Close` 记录 |

`Close` 将局部规则组合成实现侧的关闭接口。直接实现一个完整动作时可以不交换；batching 等实现可以在一次关闭中证明多个动作段。

所有前提都要由代码证明、已有引理或声明的环境契约建立。实现还要证明约定的接口边界确实满足相应关闭和发布要求。开放前缀补全是 §7 的可选扩展。

## 3. 第一大 obligation：耦合契约 `Couple`

`Couple` 是 impl 与日志之间的耦合契约，用布尔谓词 `Couple(c,H)` 表达当前 impl 状态 `c` 与整条实际日志 `H` 是否对应。初态建立它，后续操作在约定的访问边界保持它；独占代码按函数交接，并发代码按权限交接。框架对这个谓词进行参数化，具体定义由实现提供：

```text
Couple : spec fn(C, Seq<E>) -> bool
```

这个关系覆盖影响协议行为的状态，例如普通字段、压缩后的数据表示、存储依据和待发消息。它可以引用日志中的历史，并在动作尚未完成时描述中间状态。

同一系统使用一个主 `Couple`，各相关函数共同保持它。其内部可以使用 view、辅助谓词或阶段分支。例如 raft-rs 的核心耦合关系是 `state_view(c)=Replay(s0,H)`；快照或恢复需要的表示与来源关系也可以通过辅助定义表达。采用哪些关系，取决于实际数据结构和接口。

日志中的普通事件记录实际效果；`Close` 则记录已经完成的关闭证明，不声称发生了新的代码效果。每次独占或原子追加满足 `H'=H++Δ`，并恢复相应耦合关系；整个临界区内还可能有其他线程追加，见 §9。`Δ` 的参数、结果由真实代码及组件接口的契约确定，覆盖允许的成功、失败和故障结果；精确到什么程度，按 §1.4 的四条义务：实际接收 `m` 才记录 `Receive(m)`，实际发出的每条消息都有一条内容相等的 `Send`，而段内写入的顺序和 batch 展开出的中间记录是解释的一部分。仅有最终状态相等不足以说明 I/O 被准确记录，这正是 §5.3 输出绑定义务存在的原因。

维护这个谓词时，可以分别证明受影响的部分，并复用其他部分的保持性引理。例如函数只更新 term，代码中的快照、回放中的逻辑日志及所引用的版本依据均不变，就可复用原有的 snapshot 对应关系。这种复用依据具体谓词的依赖关系证明。

**细粒度并发按所有权维护 coupling。** 对独占分区 `R`，用 `Couple_R(c_R,H)` 表示它承担的局部关系。直接表示时，它在权限交接边界上是：

```text
Couple_R(c_R,H) ≜ view(c_R) = Replay(s0,H)|R
```

`|R` 表示取回放状态中属于 `R` 的部分。所有线程仍使用同一条全量日志；本次证明比较的是这条日志回放中的相应部分。若允许的其他线程操作保持该部分不变，也可以从入口的局部逻辑状态出发，回放本次 `Δ` 对它的效果来建立出口关系。仅有 `Δ` 不能代替起始状态。

各分区的权限与共享日志不变式共同组织整体耦合。线程只恢复自己开放的部分；其他线程可能正在修改自己的分区，不能要求此刻所有真实字段都直接等于回放。共享字段或跨分区关系也须纳入对应的保护范围，不能仅凭物理内存分离就省去其保持证明。§12 的行权限给出了这种拆分的具体实例。

统一的是 `Couple` 的接口及相关函数对它的保持义务，具体谓词及其维护引理由实现定义。

代码还需建立和保持 `Valid(s0,H)` 及辅助历史谓词 `I(H)`：

```text
I : spec fn(Seq<E>) -> bool
```

`Valid` 检查每条效果在其回放前态下满足 `enabled`；`I` 保存日志内部的来源与身份关系，例如某条输出对应哪个请求、某个版本对应哪次安装记录。具体证明按需要提供 `I`，没有额外历史条件时可以取为 `true`。

`I` 只检查日志。当前 RAM、运行模式以及实际存储内容与可恢复版本的保证仍属于 `Couple(c,H)` 和组件契约。第一层保持整条日志的耦合与记录准确性，日志可以仍有开放尾部。

## 4. 第二大 obligation：关闭区间并组合动作段

### 4.1 `MatchesSpec`：日志回放与 spec 状态相等

日志回放结果与 spec 状态都属于 `S`，因此框架统一定义：

```text
MatchesSpec(H,s) ≜ Replay(s0,H)=s
```

它表示按日志中的效果依次更新协议状态，得到的结果就是 `s`。这个定义对事件类型 `E`、状态类型 `S` 及效果函数 `apply` 通用，不需要为每个协议另写一套状态比较谓词。

在关闭证明中，`H` 是已闭合前缀或重排后完整段的解释前缀；`s` 从 spec 初态出发，通过对应的合法动作构造。`MatchesSpec` 检查状态相等，`InitS/NextS` 证明这条 spec 执行合法。

回放与 spec 使用同一个观察函数，因此由状态相等直接得到：

```text
MatchesSpec(H,s) ⇒ Obs(H)=obsS(s)
```

开放尾部可以产生一个包含部分更新的 `S` 状态，仍由 `Couple` 描述；基础框架不要求它已经是合法 spec 执行的末态。重排后各完整段的中间状态也是 `S`，但不必是实际代码曾停留过的状态。

### 4.2 `Exchange`：为关闭区间重排效果

区间关闭时，如果实际记录顺序与动作边界交错，可以先用 `Exchange` 重排效果，再分成完整动作段。记录已经构成合法动作段时直接关闭，使用空交换计划；临界区是否重叠不决定是否需要交换。`Exchange` 采用按 event 类型实例化的泛型证明模板；`P` 是待交换的两个相邻事件之前的解释前缀。

`TypedEvent` 提供 `encode()`，将具体事件转换为共同日志类型 `E`。`ExchangeWith<E2>` 继承这个接口，并提供两类事件之间的 `can_swap` 条件及 `prove_exchange` 证明方法；该方法须满足模板中相同的前后条件：

```text
proof fn Exchange<E1: ExchangeWith<E2>, E2: TypedEvent>(
    P: Seq<E>, e1: E1, e2: E2,
)
requires:
    Valid(s0,P ++ [e1.encode(),e2.encode()])
    E1::can_swap(P,e1,e2)

ensures:
    Valid(s0,P ++ [e2.encode(),e1.encode()])
    Replay(s0,P ++ [e1.encode(),e2.encode()])
        = Replay(s0,P ++ [e2.encode(),e1.encode()])
{
    E1::prove_exchange(P,e1,e2);
}
```

协议侧为相应事件类型对提供并验证规则实例。关闭证明确认类型化事件对应当前待交换的两条日志记录，建立前提后调用，例如 `Exchange::<PersistEvent,SendAckEvent>(P,persist,ack)`。模板本体只写一次，类型参数选择已验证的实例，每次调用仍须证明具体前缀及参数满足 `can_swap`。

不同锁或不同 key 本身不保证可交换；要检查事件的全部效果和使能条件，包括观察顺序。例如两个事件分别修改不同行，但都向同一个有序回复序列追加，交换就会改变回放结果。是否需要重排以及哪些事件可以重排，都由具体事件语义决定。

若日志事件 `E` 使用 enum，其各类事件通过 ghost 类型封装接入接口；日志本身仍是 `Seq<E>`。共享同一事件模型的实现可复用这些规则实例和公共组合证明。

需要多次交换时，实现提供有限计划 `p`，将区间 `R` 重排为 `K`。每一步都在当时的解释前缀下建立 `Exchange` 的前提，框架的公共引理组合这些调用。

用 `Reorder(P,R,p,K)` 记这份重排证明。当原日志 `P++R` 合法时，它保证：

```text
Valid(s0,P++K)
Replay(s0,P++K) = Replay(s0,P++R)
```

关闭证明因此可以在 `K` 上分段，并将得到的 spec 状态对应回实际顺序 `R`。交换限于本次待关闭区间，只生成证明用的解释序列；实际日志及已认证前缀保持。

交换和分段的具体前提，从实际日志 `H` 的来源事实与当前解释前缀 `P` 的回放状态共同导出。规则通过事件或版本身份关联两者，并证明所需的对应关系；`I(H)` 不会因为回放结果相等，就自动成为重排前缀上的 `I(P)`。

（落地，2026-10-17）库里 `Exchange` 的落地形态是**段级**的（`src/protocol/ghost_log_defer.rs`）：一个段由它记下的东西给出（`Seg`：开启记录、写与发送、label），`seg_holds(s, a)` 说它从状态 `s` 起成立（动作成立、label 与开启记录相容、发送去向合法）；两段 `commute(a, b)` 指从任何状态出发写的复合不分先后、且各自从对方留下的状态起成立当且仅当从原状态起成立（谁也不读对方写的东西）。`lemma_swap_segs` 是 §4.2 的 `Exchange` 在相邻两段上的形式；`lemma_defer` 是它迭代后的“事后补记”规则：一个段 `d` 实际发生在段序列 `segs` 之前、却记在其后，只要 `d` 与 `segs` 中每一段可交换，真实顺序 `log ++ d ++ segs` 与记录顺序 `log ++ segs ++ d` 给出同一份证书、回放到同一状态。记录级的 `swap`/`reorder`（核心末尾）仍在，但实例用的是段级。第一个实例是 kad 的路由表维护（§8.1 规则 2，`src/protocol/Kademlia/defer.rs`）。

### 4.3 `Segment`：返回已验证的效果段

关闭证明先通过 `Exchange/Reorder` 整理效果顺序，再取出完整片段 `g`。`Segment` 按具体 label 类型实例化，返回已验证的段对象 `CertifiedSegment`，包含事件序列 `events:Seq<E>` 和共同标签 `label`（`Act(a)/Tau`）。`P` 是当前段之前的解释日志，`s` 是 `P` 对应的 spec 状态。

每种 label 类型实现 `SegmentLabel` 接口，提供具体前提 `pre`、证明动作或停顿保证的 `prove`，以及标签映射 `to_label()`。实例负责合法性证明，模板统一构造返回的段对象：

```text
proof fn Segment<L: SegmentLabel>(
    P: Seq<E>, g: Seq<E>, s: S, label: L,
) -> (seg: CertifiedSegment)
requires:
    MatchesSpec(P,s)
    Valid(s0,P++g)
    L::pre(P,g,label)

ensures:
    seg.events=g
    seg.label=label.to_label()
    match seg.label {
        Act(a) => ∃s'. NextS(s,a,s') ∧ MatchesSpec(P++seg.events,s'),
        Tau    => MatchesSpec(P++seg.events,s),
    }
{
    L::prove(P,g,s,label);
    CertifiedSegment { events: g, label: label.to_label() }
}
```

返回的 `seg` 保留输入片段的顺序；调用的后置条件证明它在当前前缀 `P` 和状态 `s` 下对应合法动作或停顿。认证是这个上下文中的证明事实，单独构造一个 `CertifiedSegment` 结构体并不完成认证。段后的 spec 状态由回放得到；`Close` 仍要求各段在各自的解释前缀下满足相应保证，再将它们组合。

具体 label 类型选择相应的证明实例，动作参数仍是每次调用的值。例如：

```text
AppendLabel(v,k) → Act(Append(v))
QueryLabel(q,n)  → Act(Query(q,n))
CompactLabel(j) → Tau
```

例如 `AppendLabel` 的 `pre` 检查同一请求的 `Persist` 与 `SendAck` 效果、请求合法性及索引匹配。协议侧验证各实例的证明，关闭处建立具体前提并调用 `seg=Segment::<AppendLabel>(P,g,s,label)`；模板本体和段组合证明复用。

保持 spec 状态的 snapshot 和 recovery 步骤在本文中映射为 `Tau` 段，各用自己的 label 类型提供前提与证明；在共享核心库里它们直接记为 `Mark`，不构成段（§8）。恢复若改变 spec 中的角色等字段，则映射为相应恢复动作。

### 4.4 `Close`：统一组合模板与闭合边界推进

`Close` 是框架提供的统一组合模板，以协议的事件、状态及 spec 接口为参数。它组合已验证的交换和段证明，无需为不同 event 或具体 label 类型另写实例。

已有日志 `H` 及其最后一个边界 `b=boundaries(H).last()`。`LogInv(H)` 表示已闭合区间合法，具体定义见 §4.6；`s` 是原闭合前缀对应的 spec 状态。关闭的是当前整个开放尾部，记：

```text
F = H[..b]       // 原闭合前缀
R = H[b..]      // 本次待关闭区间，非空
```

实现提供交换计划 `p` 和分段 `G`。`G` 收集各个 `Segment` 实例在相应解释前缀下返回的段对象，保存统一的事件序列和标签；`flatten(G)` 拼接各段的 `events`。记各段边界的回放状态为 `states[i]=Replay(s0,F++flatten(G[..i]))`，其中 `0<=i<=len(G)`。

`Actions(G)` 按段顺序提取 `Act(a)` 中的动作，略过 `Tau`。`NextSeqS(s,actions,s')` 表示从 `s` 合法执行这串 spec 动作后到达 `s'`，由 `NextS` 统一派生：

```text
NextSeqS(s,[],s')          ≜ s'=s
NextSeqS(s,[a]++rest,s')   ≜ ∃t. NextS(s,a,t) ∧ NextSeqS(t,rest,s')
```

`Close` 采用以下固定 contract：它关于追加了 `Close` 记录的日志 `H' = H ++ [Close]` 作结论，调用者随后把这条记录追加到实际日志。每次关闭一个非空开放尾部，因此要求 `b<len(H)`；没有新效果时不关闭。

```text
proof fn Close(H,p,G,s)
requires:
    LogInv(H)
    b < len(H)
    MatchesSpec(F,s)
    Valid(s0,H)
    Reorder(F,R,p,flatten(G))
    ∀i. 0 <= i < len(G) ⇒ match G[i].label {
        Act(a) => NextS(states[i],a,states[i+1]),
        Tau    => states[i+1]=states[i],
    }

ensures:  // 对 H' = H ++ [Close]
    boundaries(H') = boundaries(H) ++ [len(H')]
    NextSeqS(s,Actions(G),states[len(G)])
    MatchesSpec(H',states[len(G)])
    LogInv(H')
```

`Reorder` 保证重排合法，并完整保留 `R` 的记录（交换计划为空时它就是恒等）；逐段条件正是 `Segment` 实例已经证明的动作或停顿保证。实现负责建立这些前提，模板按段归纳得到 `NextSeqS`，再用回放等式建立 `H'` 的状态对应（`Close` 记录不改变回放）。追加 `Close` 后，原有相邻区间保持，只新增区间 `H'[b..]`；它的动作序列由本次证明提供，因此得到新的 `LogInv`。观察对应由 `MatchesSpec` 直接推出。

只有一个 `Act(a)` 段时，`Actions(G)=[a]`，合法执行保证就是 `NextS(s,a,states[len(G)])`；多个动作段对应一串合法动作，全为 `Tau` 时则保持原 spec 状态。

调用者随后追加 `Close`，代码状态不变。框架由标记的 `enabled/apply` 定义证明 `Valid` 保持、回放不变；实现还要证明自己的 `Couple(c,H)` 和 `I(H)` 在追加标记后保持。如果它们只依赖回放结果，这直接由回放等式推出；若还读取历史位置或事件，则需相应的保持引理。结合新的 `LogInv`，便得到整体 `Inv`。

直接关闭单个动作时，交换计划为空，`G` 只有一个动作段；多个动作也使用同一模板。关闭结论针对新闭合前缀，后续实现函数继续准确记录效果并保持整条日志的耦合。

### 4.5 实现必须证明哪些关闭条件

实现负责证明每次实际调用 `Close` 都满足上述条件，并声明哪些接口边界要求怎样的闭合状态。例如：

- helper 可以返回开放尾部，caller 在完成相关工作后关闭。
- 返回节点证书的接口要求所认证区间已经关闭。
- 对外发布、恢复和取消工作各自有明确的边界条件。

这些条件要覆盖允许的代码路径与环境交互。只证明一个完整示例可以重排，不足以证明该接口对任意参数和路径都履行关闭 contract。

基础框架不要求所有开放尾部都能立即关闭，也不承诺它们最终关闭。

### 4.6 第二层的结论：`LogInv`

`LogInv` 是一个布尔谓词，要求每个已闭合区间都对应一串合法 spec 动作，其起点和终点分别等于区间两端的日志回放状态。

`boundaries(H)` 直接给出这些区间：第 `k` 个区间从 `boundaries(H)[k]` 到 `boundaries(H)[k+1]`。边界的结构是导出的，谓词只检查各区间的动作合法性：

```text
LogInv : spec fn(Seq<E>) -> bool

LogInv(H) ≜
    ∀k. 0<=k<len(boundaries(H))-1 ⇒
        ∃actions. NextSeqS(
            Replay(s0,H[..boundaries(H)[k]]),
            actions,
            Replay(s0,H[..boundaries(H)[k+1]])
        )
```

也就是：**对每个闭合区间，从它的起始回放状态出发，存在合法动作序列到达它的结束回放状态。** `actions` 可以包含多个动作，停顿对应空序列。相邻区间共享同一个边界回放状态，因此这些动作序列能够首尾衔接。

初始 `H=[]`，`boundaries([])=[0]`，尚无相邻区间，`LogInv` 成立。每次 `Close` 保留旧边界，新增一个已证明合法的区间。普通效果追加不是 `Close`，边界不变，所有旧区间的日志切片均不变，因此保留已有 `LogInv`。

第二大 obligation 由此建立并保持闭合部分的不变式；开放尾部的动作合法性留到关闭时证明。

## 5. 整体不变式、组合定理与对外边界

### 5.1 将两层不变式组成 `Inv`

第一层建立和保持整条日志与代码的 `Couple`，第二层建立和保持已闭合部分的 `LogInv`。整体不变式的核心是两者的合取。连同效果合法性和辅助历史事实，完整写为：

```text
Inv(c,H) ≜
    Couple(c,H) ∧ LogInv(H)
    ∧ Valid(s0,H) ∧ I(H)
```

**框架的基础是 `Inv` 保持和准确追加日志。** 对有合法访问权限、能够独占或原子地提交本次日志效果的一步操作，统一采用以下 contract。`c,H` 为这一步的入口状态，`c',H'` 为出口状态；`input/result` 为实际参数和结果，`Δ` 为本步追加的记录：

```text
exec fn Step(input) -> result
requires:
    Inv(c,H)
    Pre(input,c,H)

ensures:
    Inv(c',H')
    ∃Δ. H' = H ++ Δ ∧ Effect(input,result,c,c',H,Δ)
```

`Pre` 和 `Effect` 按具体操作实例化。`Pre` 是本次操作的业务前提；`Effect` 将输入、返回值和实际发生的效果绑定到 `Δ`，包括对应的参数、结果和 I/O。它按 §3 的记录语义证明，不以“存在某个能解释终态的日志”代替。例如，调用要求写入 10，实际写入并记录 20，可能仍满足 `Inv`，但不满足这次调用的 `Effect`。日志只增也由 `H'=H++Δ` 保证。

顺序程序的一步通常是一个函数。一把锁同时保护全部状态和日志时，一次临界区也可以作为一步。细粒度锁只保护部分状态时，每次追加仍履行本 contract，但 `Couple` 按 §3 的权限分解来维护，无须取得其他分区的真实内存。持锁期间其他分区可以追加，整个临界区的契约因此是“恢复受保护部分的 `Inv`，并准确记录本次效果”，见 §9。即使自己的整个 `Δ` 在解锁时一次追加，入口到出口的日志增长也可能包含其他线程的记录。函数返回时不声称调用者仍独占整个共享状态。

函数中的效果记录保持 `Couple/Valid/I`。对于闭合部分，分两种情况：

- 只追加普通效果时，`boundaries(H')=boundaries(H)`，原闭合区间不变，已有 `LogInv` 直接保留。
- 函数还调用 `Close` 时，建立 §4 的分段前提（需要时加交换前提），追加 `Close` 记录，并由关闭证明扩展 `LogInv`。

两部分的保持证明共同得到出口的 `Inv`。底层 helper 可以使用局部契约，由 caller 组合证明；在访问权限允许的范围内，中间步骤不必处处满足完整 `Inv`。这个范围由同步机制决定，不能跨越其他线程可以访问该共享状态的边界。

初态另证 `H=[]`、`Inv(c,[])` 成立，观察为空，并与 spec 初态对应；其中 `LogInv` 的相邻区间条件为空。

### 5.2 闭合部分的组合定理

在固定 `InitS(s0)` 的背景下，记 `b=boundaries(H).last()`、`F=H[..b]`。公共组合定理直接给出：

```text
Inv(c,H) ⇒
    ∃actions. NextSeqS(s0,actions,Replay(s0,F))
```

也就是：保持 `Inv`，就能从 spec 初态出发，用一串合法动作到达已闭合前缀的回放状态。令 `s=Replay(s0,F)`，进一步得到：

```text
MatchesSpec(F,s)
Obs(F) = obsS(s)
```

定理按 `boundaries(H)` 中的相邻区间归纳。首个边界是 0，其回放状态为 `s0`；`LogInv` 为每个后续区间提供合法动作序列。将这些序列首尾相接，即得到整个 `F` 的 spec 执行。各区间的交换与分段正确性已在调用 `Close` 时证明，组合定理统一复用这些结论。

这一定理同时给出状态对应和观察对应。它的结论针对 `F`，不自动给出整个 `H` 的状态对应或观察等式。

### 5.3 连接当前代码与外部交互

要在某个约定边界将整个当前执行的观察连接到上述 spec 执行，还需证明：

```text
Obs(H) = Obs(F)
```

结合忠实记录，便得到该边界上的实际观察与 spec 一致。`U=[]` 是充分条件，此时 `H=F`，还可将当前代码耦合与闭合状态对应直接连接。

这些边界要由实际接口或环境纪律保证。仅规定函数返回时闭合，不能自动覆盖函数内部已经发生的客户端接收；开放尾部的消息也不能未经相应证明就作为已认证输出发布。

如果实现允许在开放期间产生新的外部观察，需要另外的观察解释 contract，或使用 §7 的开放前缀扩展。基础定理本身不补出这些效果。

多个节点的闭合解释还要通过消息来源、身份和因果调度组成合法系统执行。节点分别通过关闭 contract，并不自动完成网络组合。

## 6. 同一个 spec 下的三个例子

本节用一个设计示例说明各个 contract 的分工，保留请求身份、部分压缩和存储版本等一般情形。已验证的 `contract-example` 采用其中的简化实例，具体差异见 §8；本节的全部细节不都属于该实验的验证范围。

### 6.1 共同的 spec 与观察

追加服务使用：

```text
Append(v):   L := L ++ [v]; emit Ack(len(L))
Query(q,n):  emit Reply(q,n,n >= len(L))
Deliver(m):  交付已产生的消息 m，追加到观察历史
```

动作绑定真实请求和身份。以下效果轨迹省略请求记录，`Close` 记录在叠加图（§6.5）中以竖线表示；实际证明仍需保留请求来源与观察对应。

`L` 是获得持久性保证的逻辑序列。请求和客户端接收作为观察；网络允许延迟、丢失和重复投递，物理发送时刻隐藏。每次真实接收必须有真实发送依据。本例每个追加请求只提交一次，每个 Ack 至多实际发送一次；重发实现需额外的段规则。

本例的协议状态 `S` 包含逻辑序列 `L`、累计消息集合、逻辑请求视图及完整观察。消息交付后不从累计集合中删除元素；请求视图记录已接收和已提交的请求身份与参数。

`Ack(k)`、`Reply(q,n,result)` 是消息；发送它们的效果事件分别记为 `SendAck(k)`、`SendReply(q,n,result)`。`SendAckEvent` 和 `SendReplyEvent` 是相应的类型化事件封装。

记 `D(H)=Replay(s0,H).L` 为日志形成的完整逻辑序列。实际 RAM 表示与存储依据通过 `Couple` 连接；日志与 spec 的对应直接使用统一定义 `MatchesSpec(H,s) ≜ Replay(s0,H)=s`，比较的是整个协议状态。

三个例子共用数据表示 `image=(base,sum,tail)`：前 `base` 个条目压缩为摘要 `sum`，其余条目保留在 `tail`。定义：

```text
ImageRep(image,D) ≜
    0 <= image.base <= len(D)
    ∧ image.sum = sum_of(D[..image.base])
    ∧ image.tail = D[image.base..]
```

正常运行时，`ImageRep(c.image,D(H))` 是 `Couple` 的数据部分；消息、请求、观察和存储依据由其他部分描述。恢复期间使用同一 `Couple` 的模式分支，见 §6.4。以下分别展开每种操作影响的部分，并证明其余部分保持。

每个例子都沿用 §5 的 `requires Inv / ensures Inv`。关闭示意中，`b=boundaries(H).last()`、`F=H[..b]`，`s=Replay(s0,F)` 是旧闭合前缀对应的 spec 状态。

### 6.2 Batching：到关闭时整体分解

从空数据开始，代码先持久化两个值，随后回复查询并发送两个 Ack，依次产生：

```text
P1=Persist(10); P2=Persist(20); Q=SendReply(q,1,false)
A1=SendAck(1); A2=SendAck(2)
```

先证明 `Couple` 的保持。持久化成功后，`image` 从 `(0,0,[])` 变成 `(0,0,[10,20])`；追加 `P1,P2` 后，`D(H)` 同样变成 `[10,20]`，因此 `ImageRep` 成立。查询和发送函数分别记录实际回复与 Ack，并保持消息、请求和观察的对应。已验证代码通过一次 `persist_batch` 写入整个 batch，`batch_effect` 证明其结果与逐条效果的回放一致，适用于任意 batch 长度。操作内部不对其他访问者开放，回放经过的 `[10]` 不必是一个可观察的存储版本；持久存储仍采用成功完成的同步内存模型。

一个完整的 `Append` 段包含匹配的 `Persist` 和 `SendAck`。在只有 `P1 P2 Q` 时，`Couple` 已描述当前数据和消息，`LogInv` 仍约束原闭合前缀；各函数保持 `Inv`，本次区间继续开放。效果齐全后，关闭证明将记录重排为：

```text
P1 P2 Q A1 A2
    → P1 A1 P2 A2 Q
    → [P1 A1] [P2 A2] [Q]
    → Append(10); Append(20); Query(q,1)
```

重排使用 `Exchange::<SendReplyEvent,SendAckEvent>` 和 `Exchange::<PersistEvent,SendAckEvent>` 两种实例；每次调用都在当时的前缀下建立 `can_swap`，这些调用组成交换计划 `p`。随后对排列好的片段逐段调用 `Segment`：

```text
g1 = Segment::<AppendLabel>(F, [P1,A1], s, AppendLabel(10,1))
g2 = Segment::<AppendLabel>(F++g1.events, [P2,A2], s1, AppendLabel(20,2))
g3 = Segment::<QueryLabel>(F++g1.events++g2.events, [Q], s2, QueryLabel(q,1))
Close(H,p,[g1,g2,g3],s)
```

`s1`、`s2` 分别是执行前一个段后得到的回放状态。追加段检查 `Persist` 与 `SendAck` 的匹配及动作前提，查询段检查回复与该处数据一致。`Close` 组合三个段，证明本次区间对应 `Append(10); Append(20); Query(q,1)`，调用者随后追加 `Close` 记录，扩展 `LogInv`。实际效果记录保留原有顺序。

如果查询回复在区间关闭前已经被客户端接收，基础闭合定理尚未解释这一新增观察，需要 §7 的补全或观察边界契约。已验证的小实验只允许在闭合边界交付消息。

沿用这里的交换路线推广到任意长度 batch 时，需要构造相应的交换计划和段序列，再调用同一个 `Close`。§10 采用另一条已验证的路线：归纳构造动作路径，再交给同一个关闭 contract。请求和交付记录也要由各自的段规则处理。

### 6.3 Snapshot：关闭一个表示保持的停顿段

从已闭合的 `D=[10,20]` 出发，压缩代码改变表示，并记录 `Compact(2)`：

```text
image: (0,0,[10,20]) → (2,30,[])
D:     [10,20]      → [10,20]
```

先证明 `Couple` 的保持。设旧表示满足 `ImageRep(old,D)`，压缩 `j` 个 tail 条目，其中 `0<=j<=len(old.tail)`。代码需要建立以下字段关系：

```text
new.base = old.base+j
new.sum  = old.sum+sum_of(old.tail[..j])
new.tail = old.tail[j..]
```

序列切分引理据此推出 `ImageRep(new,D)`；消息、请求、观察和存储依据的对应由保持性引理保留，得到更新后的 `Couple`。这些表示引理就是压缩函数维护统一耦合契约的具体证明。

再证明关闭条件。本例的 `Compact(j)` 只记录表示变化，其效果语义保持整个 `S`：`apply(x,Compact(j))=x`。因此 `CompactLabel` 的 `Segment` 实例在匹配该事件并建立合法性前提后，证明 `Tau`。本次区间无需交换：

```text
seg = Segment::<CompactLabel>(F, [Compact(j)], s, CompactLabel(j))
Close(H,[],[seg],s)
```

`Close` 得到 `NextSeqS(s,[],s)`，把这个停顿区间纳入 `LogInv`。`Couple` 已由表示证明保持，两层合起来得到压缩函数出口的 `Inv`。

历史提供完整 `D`，使表示证明可以直接检验 `[10,20]` 的摘要是 `30`。错误摘要 `999` 会使 `ImageRep` 不成立，即使 `Compact` 的回放效果仍是停顿，也无法通过 `Couple` 的检查。

压缩后再追加 `30`，仍使用原追加段规则；实际表示变成 `(2,30,[30])`。`sum` 是最小示例，应用快照需要自己的执行函数与等式，不代表 raft-rs 已验证应用快照 payload。

### 6.4 Recovery：从已闭合状态恢复表示

本例从已闭合的 `D=[10,20]` 出发，镜像已成功安装为持久版本 `v`，没有未决写入。随后代码暂存一个尚未提交的值，经历 crash 并恢复：

```text
已闭合 D=[10,20]，安装 image=(2,30,[]) 成功并记录 InstallDone(v)
→ Stage(30) 到可取消的私有 buffer
→ Crash，RAM 丢失
→ Load(v)
→ Restore(v)，RAM=(2,30,[])
```

先证明每个阶段的 `Couple`。它的共同部分保留镜像实际安装的依据，并要求所有允许恢复的版本都表示当前已提交的 `D(H)`；各运行模式的数据对应如下：

| 模式 | 同一个 `Couple` 中的数据对应 |
|---|---|
| Ready | `ImageRep(c.image,D(H))`，RAM 表示完整逻辑数据 |
| Down | RAM 已丢失，持久化依据保证允许恢复的版本仍表示 `D(H)` |
| Loading | 已完成读取、尚未恢复 RAM；加载镜像来自选定的持久版本，满足 `ImageRep(loaded,D(H))` |

安装接口的成功结果将对象、版本、内容与日志位置绑定，并提供声明的持久性；读取接口保证返回内容来自该版本。代码据此证明 `ImageRep(loaded,D(H))`，Restore 再将内容写回 RAM，建立 Ready 分支的对应。这些接口契约和表示引理为维护 `Couple` 提供依据，Down 和 Loading 阶段也始终保持这个谓词。

私有 buffer 的取消还要证明没有丢弃已提交数据，也没有必须保留的输出或其他已提交操作依赖它。消息、请求与观察的对应继续保持。各路径由此建立 `Couple/Valid/I`。

再证明关闭条件。在这个实例中，`InstallDone(v)`、`Stage(30)`、`Crash`、`Load(v)` 和 `Restore(v)` 都保持整个协议状态 `S`。这些效果分别由 `InstallLabel(v)`、`StageLabel(30)`、`CrashLabel`、`LoadLabel(v)` 和 `RestoreLabel(v)` 的 `Segment` 实例证明为停顿。各步骤无需交换，例如 Restore 的关闭为：

```text
seg = Segment::<RestoreLabel>(F, [Restore(v)], s, RestoreLabel(v))
Close(H,[],[seg],s)
```

每次 `Close` 将一个停顿区间纳入 `LogInv`；结合各模式下已经保持的 `Couple`，对应函数出口继续满足 `Inv`。失败和再次 crash 若属于允许路径，也要证明相应的耦合与段前提；网络交付使用自己的动作段。

历史保留真实事件，包括私有修改和 crash。取消 buffer 由真实更新及 frame 证明，不是删除日志。ghost 历史不需要写入磁盘，重启代码仍从实际存储获取数据。

恢复若改变 spec 相关角色等字段，就关闭为相应恢复动作，而非 `Tau`。如果 crash 打断了尚未关闭的协议动作，或写入结果未知，需要 §7 所述的额外规则，不能直接套用本例。

### 6.5 三个 pattern 叠加

用竖线表示日志中的 `Close` 记录；batching 的五条效果在完成交换与分段证明后整体关闭：

```text
P1 P2 Q A1 A2 | Compact(2) | InstallDone(v) |
Stage(30) | Crash | Load(v) | Restore(v) |
```

每段工作都遵循相同流程：实现函数准确记录效果并保持 `Couple`，关闭证明建立所需的 `Exchange/Segment` 前提，再由公共 `Close` 扩展 `LogInv`。前后均保持同一个整体 `Inv`。

| Pattern | 实现侧的具体证明 | 关闭时的规则实例 | 新区间对应的动作 |
|---|---|---|---|
| Batching | 持久化结果、查询回复、Ack 来源与日志一致 | Ack 交换规则，`AppendLabel/QueryLabel` | 两个 Append 与一个 Query |
| Snapshot | 压缩后的表示仍满足 `ImageRep`，其余耦合关系保持 | `CompactLabel`，空交换计划 | 空动作序列，即停顿 |
| Recovery | 持久版本来源、读取绑定及各模式的表示对应 | 各恢复步骤的 label，空交换计划 | 空动作序列，即停顿 |

具体变化集中在 `Couple` 的维护证明和规则实例的前提；`Segment` 的接口、`Close` 的组合证明以及 `LogInv` 的定义共同复用。Batching 使用 `Exchange` 整理效果，snapshot 和 recovery 使用空交换计划。这条叠加轨迹在 batch 闭合后再压缩和恢复，逻辑数据保持 `D=[10,20]`；中途 crash 的情况见 §7。

## 7. 可选扩展：开放观察与中途 crash

### 7.1 需要解释开放前缀时的 `Complete`

如果目标要求在动作尚未关闭、已有外部观察的时刻解释整条日志，可以增加补全规则：

```text
Complete(H,Hc) ≜
    Hc 保留所有实际记录及其相对顺序
    ∧ 新插入的效果只补足已有未完成动作，身份与依据匹配
    ∧ Valid(s0,Hc)
    ∧ Obs(Hc)=Obs(H)
```

补全只构造见证，不追加到实际日志，也不承诺代码以后执行缺失效果。再验证 `Hc` 的交换和分段，可以得到开放前缀的 spec 解释。

例如 `P1 P2 Q` 后查询回复已经交付，在选定网络模型下，可证明补入 `SendAck` 效果、保持对应的 Ack 未交付，不改变已有观察。若当前停在 Down，补全应在经证明合法的位置进行，不能要求 Down 实际执行发送。

这是一项更强的证明目标。协议与实现要另证所需开放前缀都能满足补全、交换和分段条件；基础框架没有这项义务，也不从“最终能关闭”推出它。

### 7.2 中途 crash 与取消

Crash 可以留下开放尾部。整条日志仍要准确记录 RAM、存储和输出变化，旧闭合前缀的证书继续有效。但旧证书不自动解释开放部分已经发生的效果，也不授权任意截断历史。

要在恢复后取消或继续这部分工作，需要明确的取消、恢复动作或持久前缀连接规则。已经发送的消息和已经发生的观察必须保留依据，可能在恢复后交付的消息也要考虑。

例如只持久化 `[10]` 却发送 `Ack(2)`，恢复后读回 `[10]`，存储内容可能正确，但 Ack 来源及恢复兼容性仍不成立。写入结果未知则要分别处理故障模型允许的候选结果。

## 8. 复用分工与落地检查

| 层次 | 可复用资产 | 具体义务 |
|---|---|---|
| 框架 | 回放、MatchesSpec、日志追加的保持性引理、交换上下文引理、关闭推进、动作／停顿段组合 | 通用定理证明一次 |
| 协议效果库 | 效果语义、动作段与交换规则 | 请求、guard、消息及历史来源的协议含义 |
| 表示与存储适配 | 表示引理，对象／版本／内容连接模式 | 实际布局、编码、存储 API 与失败模型 |
| 实现 | 不变式保持与关闭证明的组织方式 | Couple 及其保持引理、准确记录实际效果、Inv 保持、Close 前提和规定边界条件 |

同一协议、同一效果接口下，函数划分和 batch 大小变化应主要影响实现证明。新表示、故障语义或交错可能需要新增适配和规则，具体成本应说明。

当前资产与范围：

| 代码 | 已有结构 | 与本设计的关系 |
|---|---|---|
| [ghost_log_core](../../../src/protocol/ghost_log_core.rs)（分支 `raft-rs`，2026-10-14） | 本设计的共享库：`LogProtocol`（状态、字段、值、标签、消息、标记类型；`init`、`apply`、`enabled`、`action_holds`、`init_ok`、`next` 及两条证明义务）、`Entry<P>`、`replay`、`valid`、由 `Close` 导出的 `boundaries`、`refines`（opaque）、`log_inv`、push/close/前缀/restrict 引理、入口定理、交换模块 | `Couple` 由实现定义；`Segment` 是 `action_holds`；`Close` 是 `lemma_log_inv_push_close`，每条 `Close` 一个动作；`LogInv` 是 `log_inv`；`Tau` 是 `Mark`。未采用一条 `Close` 对应多个动作的 `LogInv`（组合要在区间内迭代） |
| [ghost_log_toy](../../../src/examples/ghost_log_toy/)（同分支） | 本文的追加服务作为核心库的实例：batching、snapshot、recovery 在同一实现上，无交换读法（每个动作自己关闭段），物理发送与存储、崩溃事件为 `Mark` | 35 项通过；`scripts/ghost_log_toy_negatives.py` 的五个负例被拒。raft-rs 是同一核心的另一实例（`docs/ghost-log/raftrs/coupling.md` §5b 的对照表） |
| [Raft ghost_log](../../../src/protocol/Raft/ghost_log.rs) | 核心库在 Raft 的实例：`Entry` 即核心的 `Entry<RaftP>`，分段谓词和引理转发核心；Raft 自有的是 `wf`（标签与触发器）、`routed`、证书与读输出见证，即本文的 `I(H)` | 基础闭合目标的实例；`enabled ≡ true`，局部条件都在 `I(H)` |
| [raft-rs coupling](../../../src/ports/raftrs/coupling.rs) | inv_mid 维护全日志耦合；inv 加 fully_closed；close_seg 检查动作并追加 Close | 实现侧的不变式保持与关闭证明的参照 |
| [Mako coupling](../../../src/ports/mako/core/src/coupling.rs)（分支 `work/mako-raft-log-refinement`，2026-10-15） | 同一 Raft 实例的第二个实现：`ginv` 维护全日志耦合（`replay == state_view`，代码没有副本的 spec 字段直接从回放读，`g_log_` 是唯一 ghost 状态）；每个核心调用一个日志形状函数加一条 ginv 保持引理；关闭走库的 proof 形式 ghost 操作 `lemma_group_open/set/send/close`（`ghost_log_local`）；入口 `step` 另 ensures `sends_recorded`：shell 从返回值发出的每条消息（`reply_send` 读出的 (rank, 消息) 对）都是本次调用记下的 `Send`（raft-rs `wire_ok` 的对应物） | 实现侧的第二个参照：日志在 ghost 代码里整段写入时的组织方式；`Segment`/`Close`/`LogInv` 与组合都是库的，`Valid` 为空同 raft-rs；输出与日志的绑定是定理而非对 shell 代码的阅读 |
| libp2p-kad 的两层日志（2026-10-14/15）：lookup 日志（第一刀的 `src/ports/libp2p_kad/ghost_log.rs`，只在分支 `libp2p-kad-fixes` 上，已从 main 移除）、[节点日志](../../../src/protocol/Kademlia/ghost_log.rs)（K 线，在 main 上） | lookup 日志是库的段列表编码 `ghost_log_segs` 的实例（`SegProtocol`：写、步、状态不变式、`enabled`），`Close` 是库的 `close`，`LogInv` 是 `log_wf`，`Valid` 为空；节点日志自 2026-10-15 晚起直接就是核心的 `Entry<KadNodeP>`（`Open` 的载荷进 `Close` 的 label；翻译路线已退役），`log_inv` 是库的 `group_ok_from`，两条段引理走库的 group 操作；节点 port 的六个 ghost 缓存改为从回放读，日志只增（`log_grows`，每个入口都保证；此前三处用存在量词换日志的地方已改为具体延长）（H）；2026-10-16 起输出也绑定到日志：`inv` 多一条 `queue_ok_seq`（队列里每个会上线的 `NotifyHandler` 都是日志里本节点发给该 peer 的 `Send`，消息体由 `transport::says` 对应），`poll_k3` ensures 交给 swarm 的事件已记录（raft-rs `wire_ok`、Mako `sends_recorded` 的对应物） | 非 Raft 协议的第一个实例，两种编码（段列表、翻译后的记录流）都接到同一核心；节点级的分布式组合（`protocol/Kademlia/compose.rs`，2026-10-15）也是公共组合定理的实例（一段 = 一次时钟步加一次节点步，环境前提带时钟与时限）；lookup 级的条件组合（`composition_*.rs`）与此无关，仍是 kad 自己的 |
| [Timely worker 日志](../../../src/protocol/Timely/ghost_log.rs)（2026-10-16 重构；同日 R7 搬到协议侧，port 的 `glog.rs` 只剩桥） | 第四个实例：`TimelyP<T>`，状态是 worker 视图（`temp`、`prop`），一个 worker 动作一段（`action_seg`，走库的 group 引理），接收消息的 `Recv` 是开启记录、发送者与 FIFO 位置进 label；`Couple` 是门内 `replay == lview`；输出耦合是日志里的 `Told` 标记（`told_at`），`Valid` 为空；原来的 `views`/`seg_ends`/`told`/`trace` 四份历史全部改成从日志读或改成见证（H） | Raft 之外的第二个非 Raft 实例；组合自 2026-10-16 起是公共 `ComposeProtocolEnv` 的实例（`src/protocol/Timely/ghost_log_compose.rs`）：Combined 模型里不属于任何 worker 动作的环境步（`RecvCap`、`Deliver`）记成日志里的**环境标记**，由两个可信钩子在边界写入（`extract_progress` 的 consumeds、`harvest_inputs` 的输入计数），`eadmits` 就是对那段未验证代码的全部信任；模型里 `RecvUpd` 的 `init` 守卫不是环境义务，从证书推出（`theorem_compose_timely_t`） |
| [组合定理（公共）](../../../src/protocol/ghost_log_compose.rs)（2026-10-15）与 [Raft 实例](../../../src/protocol/Raft/ghost_log_compose.rs) | 节点证书按调度折叠成分布式状态，环境前提逐段给出，定理对任何 `ComposeProtocol` 成立：协议提供分布式状态、一段的折叠步、next 关系、自己的折叠不变式、环境前提和"一段即一步"引理；Raft 的包集、历史变量和动作推理留在实例里 | 对外发布与网络组合的接口依据；raft-rs 与 Mako 用的名字原样保留；2026-10-16 起另有 `ComposeProtocolEnv`/`theorem_compose_env`：日志里的**环境标记**（协议用 `is_env` 选出的 Mark，由边界上的可信钩子写入，代表验证区域外的组件执行的模型步）也作为调度事件，走 `estep`/`eadmits`，证书多一条 `env_ok`（环境标记只出现在闭合点）——给 Timely 的 `RecvCap`/`Deliver` 用 |
| [storage](../../../src/ports/raftrs/storage.rs) 与 [raft_log](../../../src/ports/raftrs/raft_log.rs) | 历史与压缩表示关系 | 表示与恢复来源的实例依据 |
| group-commit log_refines：`experiments/ghost-log/group-commit-comparison/ghost_log.rs` | 任意合法前缀的动作见证及完整接收观察 | §7 开放前缀扩展的证据，不作为基础目标 |
| shared-pattern framework：`experiments/ghost-log/shared-pattern-framework/framework.rs` | 交换、分段组合及可选补全检查 | 复用组合构造，补全与闭合接口分开 |
| [contract-example](../../../experiments/ghost-log/contract-example/README.md) | 类型化 Exchange/Segment、统一 Close、LogInv 组合定理，以及实际代码的 Couple/Inv 保持；顺序与并发共用任意长度的动作路径构造和关闭规则 | 本设计的可行性实验，自带一份框架实现；`ghost_log_toy` 是共享核心上的对应实例 |

表中 group-commit 与 shared-pattern 两项是此前尚未提交的本地实验。`contract-example` 包含顺序与并发的可执行实例，使用 `--no-cheating` 验证；最新验证、运行与负例结果见实验 README。

`examples.rs` 的顺序验证驱动 `batch_scenario(server, batch, limit)` 选择“整批写入、一次查询、逐条 Ack、关闭日志”的调用流程，batch 大小、内容、查询参数和已有闭合历史可以任意变化；前提为 Inv、已闭合历史、Ready 模式及容量足够。它复用服务操作 `persist_batch/reply/ack`，逐步证明精确的日志与消息序列，再通过 `rules.rs` 中顺序与并发共用的 `normalize/close_complete` 关闭日志。这个流程属于示例客户端，其他调用者可以按操作与关闭契约组织不同的执行顺序。旧条目的确认状态由已闭合历史的 spec 路径推导，无须另加 Ack 前提。完整示例还在 batch 闭合后执行 snapshot 与 recovery，客户端交付也限定在闭合边界。并发扩展见 §10–11。

数学接口在代码中的表示如下：

| 文档定义 | `contract-example` 中的代码 |
|---|---|
| `s0`、`apply`、`NextS` | 初态取 `model::init()`，效果函数为 `Model::effect`；动作使用确定性函数，因此 `NextS(s,a,t)` 编码为 `action_enabled(s,a) ∧ t=action(s,a)` |
| `MatchesSpec(P,s)` | 直接使用 `replay(s0,P)=s`；`segment/close` 内部计算这个 `s`，省去单独的参数 |
| `Exchange/Segment` 的规则前提 | 文档允许前提读取整个 `P`；代码中的 `can_swap/pre` 只接收 `replay(s0,P)`，本次规则均可由该状态决定。依赖历史来源的规则接口仍待扩展 |
| `Reorder`、逐段条件 | 分别编码为 `plan_valid` 加重排结果等式，以及 `groups_ok`；后者在每段的实际解释起点检查 `segment_ok` |
| `Close` | 证明函数返回 `()`，保证 `H.push(Close)` 满足 `LogInv/Valid`、回放不变且整个尾部已闭合；调用者追加标记。边界由日志导出，不另存边界序列。`couple_close` 证明本例的耦合在追加标记后保持，`I(H)=true` |
| `Obs` | 具体 `Service` 的 `observe` 返回完整 `received` 序列。泛型 `Model` 允许任意观察类型，尚未把“累计、只追加”这一纪律写成 trait 的证明义务 |

三个 pattern 的实例范围也有以下区别：

| §6 的设计示例 | 已验证实例 |
|---|---|
| 请求身份 `q`、请求视图及请求观察 | 输入直接作为调用参数；状态只有 `entries/sent/received`，观察只包含客户端接收，`I(H)=true` |
| 先写入多条记录，再发送确认 | 顺序与并发实例共用一次处理任意大小 batch 的 `persist_batch`；顺序验证驱动 `batch_scenario` 接查询和逐条 Ack，并复用一般关闭规则 |
| `Compact(j)` 压缩部分 tail | 压缩全部 tail，即 `j=len(tail)`；代码事件 `Compact` 无参数 |
| 对象、版本 `v`、内容与历史安装位置绑定 | 单个同步持久镜像，直接保持 `disk.rep(D(H))`；没有版本选择或历史安装位置契约 |
| Loading 及恢复 | `load` 完整复制后才进入 Loading，随后可以再次 crash；未覆盖读取循环内部崩溃 |

这些差异限定了实验的证据范围。`LogInv` 的量词定义、普通事件追加保持、整个开放尾部的关闭及闭合区间组合已经按一般参数验证；请求来源、存储失败、开放动作中途 crash 和生产系统适配仍是后续工作。

小实验已经打通任意大小 batch 的效果记录、Inv 保持、关闭组合以及闭合后的 snapshot/recovery。§10–11 将同一套操作与关闭规则用于并发执行。后续补入实际请求和存储接口，连接目标系统的发布与故障边界；需要更强范围时加入开放前缀扩展。

验收检查两件事：每次关闭及约定边界都有具体证明；新增 pattern 后，表示／来源／局部前提变化，而已有动作与组合定理可以复用。基础框架不以补全任意开放前缀作为验收要求。

### 8.1 已落地与目标接口（2026-10-16）

§4 的接口是目标形态；三个生产实例（raft-rs、Mako、kad 节点 port）落地时用的是其中一部分，其余以更朴素的方式达到同样的结论。下表按接口列出差距，便于判断哪些是设计、哪些只是尚未用到。

| 接口 | 文档（§） | 已落地 | 差距 |
|---|---|---|---|
| `Segment`（类型化段对象） | §4.3 | 库有 `ghost_log_segs::Segment<Q>`（`SegProtocol`），用于 kad 的 lookup 日志（分支 `libp2p-kad-fixes`）；三个生产节点日志走核心的 group 引理（`lemma_group_open/set/send/close`、kad 的 `full_seg`），一段一动作 | 生产代码不构造段对象；段的"类型"是 `Close` 的 label |
| `Exchange`/`Reorder` | §4.2 | 核心末尾的 swap 模块（记录级 `ExchangeWith`、`Exchange`、`valid_from` 上陈述）无使用者；**2026-10-17 起段级版本 `ghost_log_defer`（`Seg`、`commute`、`lemma_swap_segs`、`lemma_defer`）有一个使用者**：kad 的路由表维护（`Kademlia/defer.rs`：`table_free` 步与维护步两两可交换，`theorem_deferred_maintenance`） | 生产代码仍不在关闭时重排；§4.2 的规则以“事后补记”的形式用到，见下面规则 2 |
| 回放与观察 | §1.2 | 核心的 `replay_from` 只折叠 `Set`；发送由 `seg_sends` 与 `Send` 记录投影 | 回放相等不蕴含发送观察相等；I/O 一侧靠输出/输入绑定（§1.2 义务 2、3） |
| 闭合前缀末端 | §1.2 | 核心 `last_boundary`：紧跟边界的 `Mark` 延长闭合前缀 | 本文的 `boundaries(H).last()` 只看 `Close` |
| 多动作 `Close` | §4.4 | 核心的 `Close` 一段一动作（`action_holds` 看一个 label） | 一次调用关闭多个动作 = 同一调用内连续多段（Mako `fae_groups` 每条目一段，raft-rs 的 batch 同） |
| 输出绑定（§5.3 的发布边界） | §5.3 | raft-rs `wire_ok`；Mako `sends_recorded`（`step` 的返回值；tick 的正文从 `AppendSend` 的 `cmds_/terms_/entry_term_` 读，`payload_ok` 把它接到日志，2026-10-16）；kad `queue_ok_seq`（`inv` 的一条，`poll_k3` 交出的事件；回复绑到 `request_id` 命名的流 `stream_rpc`，记录的 publisher 与 TTL 形状也在内，2026-10-16） | kad 给应用的 `GenerateEvent` 自 2026-10-16（K3-10）起也是定理：spec 报告的查询结果事件（找到记录/提供者、最近节点、发布结果）各绑定到日志记下的一条输出（`ports/kad/outputs.rs` 的 `event_ok`，进 `queue_ok_seq`，`poll_k3` 对返回的事件也保证）；kad 请求侧的流身份留在 KG2（handler 以 query 标流）。Timely 自 2026-10-16 R8 起也是定理：`Subgraph::logs_core` 含 `spec_sent() == sends_of(log)`（传输层的记录等于日志 `Send` 的消息序列），顺带修掉一处空洞化风险（没发出去却记了 `SendUpd`，见 timely/roadmap §10 R8） **2026-10-17 起库里有统一模块 `ghost_log_bind`**：输出 = 日志里某条记录见证（`witnessed`/`bound`，队列的增长、延长、出队三条引理）或 = `Send` 记录的投影（`sends_of`）；kad 的 `sent_ok`/`queue_ok_seq`/`event_ok` 和 Timely 的 `sends_of` 是它的实例，raft-rs 的 `wire_ok`（`ghost_log_wire`）与读输出（`ghost_log_outputs`）是见证形的两个早先的特例，Mako 在独立 crate 里未接 |
| 宿主边界 | §5.3 | raft-rs 的 `Ready`/`Persisted` 标记；Mako 的 host-contract.md | 带持久证书的 Verus 宿主、Mako 的 S1 仍待做 |
| `H`（§1.2） | §1.2 | 三个实例的日志都是唯一的 ghost 历史（kad 另证只增 `log_grows`） | 语义见 §1.2 的补充：认证解释，而非逐笔记录 |

**两条适配规则（实践里代替 `Exchange` 的东西）。**

1. *batch 展开。* 一次调用处理一个 batch（多条日志条目、一个 tick 的多条 AppendEntries）时，不把它当一个跨多条记录的动作去交换，而是在同一调用里连续关闭多个单动作段：每段自己的 `Set` 和 `Send`，自己的 label。输出按段投影：上线的那条应答是最后一段的 `Send`（Mako 的 `ae_log`/`lemma_ae_log_send`），每个分量各自一段（`send_segs`）。这样 `Exchange` 的前提（相邻效果可交换）根本不出现。
2. *事后补记（deferred catch-up）。* 效果先在日志外发生、稍后补记为段。kad 的做法是一条不变式 `live_ok`：活路由表与日志里的表之间的差恰好是若干合法的维护步，下一个碰表的入口用 `catch_up` 把这些步补成段。**2026-10-17 起这是库里证过的一般规则**（`ghost_log_defer::lemma_defer`）：补记段与中间每一段两两可交换（`commute`，即 §4.2 的 `Exchange` 前提）⇒ 真实顺序与记录顺序是同一份证书、同一个终态；kad 的实例（`Kademlia/defer.rs`）证明了维护步只读写 `table`/`manual`、而除四个读表的步与九个 routing 步之外的每个步都不碰它们（`lemma_table_frame`、`lemma_free_frame`），因而两两可交换（`lemma_maint_commutes`）。port 侧仍留一条纪律而非定理：碰表的入口先 `catch_up`——这保证维护被推迟经过的段都是 table-free 的，是定理的边条件。

这两条和 §6 的三个 pattern 一样，都不改 `Close` 与 `LogInv` 的定义；它们限定的是实现如何把效果排成段。

## 9. 并发的固定 contract：每步保持，跨步按需证明

**每一步都保持 `Inv` 并准确追加日志；只有后续操作依赖之前建立的事实时，才证明所需的跨步骤关系。** 本节给出统一接口设计；§10 验证单写者与查询，§11 验证多写者及按需 `Resume`，§12 验证行级锁和共享 ghost 日志，并在锁的原子释放操作中提交记录。原子操作只讨论顺序一致内存序（`SeqCst`）。

### 9.1 同一个步骤 contract，不同的访问边界

§5.1 的 `Step` 是共同的证明单位。它可以记录部分效果，不要求完成一个 spec action，也不要求每步调用 `Close`。`LogInv` 和对外观察的要求仍由 §4–5 规定。

| 执行方式 | 在哪里取得和恢复 `Inv` |
|---|---|
| 独占所有权或独占分区 | 对所拥有的状态与日志，沿用顺序函数 contract；交接时传递对应的状态、历史和证明依据 |
| 同一把锁保护全部状态和日志 | 取得锁时获得当前 `Inv`，释放锁前恢复；一次临界区可组合多个普通函数 |
| 分区锁或行锁，共享一条日志 | 各锁交接对应部分的不变式和权限；每次追加原子地协调共享日志，可以解锁时整段追加，也可以分步记录 |
| 顺序一致的原子操作 | 在一次原子操作及其 ghost 更新中取得和恢复共享 `Inv` |

下文固定一份共享状态及其权威日志 `H`。状态和日志的修改权限由所有权、锁或原子不变式机制提供，不能仅凭持有一个日志值就修改共享历史。只读访问没有修改该状态和日志的权限；若查询也追加共享日志，需取得相应的更新权限。§10 的查询使用写锁。

各线程独占不同分区或 Actor 状态时，可以分别使用局部 contract，再按 §5.3 的组合层连接历史。也可以让多个分区共用一份权威日志，由共享 ghost 资源协议协调追加，见 §12。多个局部日志不能直接当作同一份 `H`，也不能从一个锁推出其他锁所保护的状态不变。

对持有分区 `R` 权限的一次临界区，外层 contract 可以统一写为：

```text
进入时：Inv_R(c_R,H) ∧ Pre
退出时：Inv_R(c'_R,H') ∧ H ⪯ H'
        本次 Δ 按序、按记录语义准确追加到 H' 相对 H 的新增部分中
```

`Inv_R` 是整体 `Inv` 中由该权限负责交接的部分，包含 §3 的局部 coupling；日志合法性等共享部分由日志资源协议保持。`H,H'` 是同一条全量日志在边界处取得的版本。`Δ` 可以是新增后缀中的非连续子序列，其他线程的记录可以穿插其中；每条记录的参数、结果和归属由本次操作的 `Effect` 绑定，不能仅凭存在同值事件就算完成记录。这个关系由各次精确追加及其组合建立。

在每次追加处，§5.1 的等式 `H_after=H_before++Δᵢ` 仍成立。整段追加时只有一个 `Δᵢ=Δ`；分步记录时，`Δ` 是本次各个 `Δᵢ` 按序连接的结果。记录方式的选择见 §9.6。

### 9.2 锁与原子操作的边界 contract

以下接口对应同一把锁保护状态和日志的情况。锁接口提供受保护状态及其不变式，并将释放操作绑定到实际取得的锁和历史：

```text
acquire(shared) -> (c,H,guard)
ensures:
    Inv(c,H)
    guard 属于 shared，并记录本次取得的 H_acq = H

release(guard,c',H')
requires:
    guard 与归还的共享对象匹配
    Inv(c',H')
    H_acq ⪯ H'
```

`⪯` 表示日志前缀。guard 将 `H_acq` 绑定到本次真实取得的历史，调用者不能替换这份快照。它不保存独立业务状态。释放 contract 负责不变式和历史延续；临界区内每个操作仍须履行 `Step` 的精确 `Effect`，仅检查前缀不能代替准确记录。

原子操作使用同一个 `Step` contract，但合法的保护范围只有一次原子操作及其 ghost 更新：

```text
在原子不变式规则允许的范围内：
    取得当前 Inv(c,H)，建立本步 Pre
    执行原子操作，依据实际结果追加 Δ
    证明 Effect(input,result,c,c',H,Δ) 和 Inv(c',H++Δ)
```

状态更新与日志更新在证明中属于同一个原子步骤。Verus 的 [atomic_ghost](https://verus-lang.github.io/verus/verusdoc/vstd/atomic_ghost/index.html) 提供这一机制；普通 ghost 赋值本身不提供跨线程同步。`load → 计算 → CAS` 要按各次原子操作分别证明，不能整体当作一个步骤。`Inv` 必须容纳这些步骤之间可被其他线程观察的状态；锁版本的具体谓词可能需要调整。

### 9.3 按需使用的跨步骤 contract

如果下一步只使用当前状态，直接由当前 `Inv` 和检查结果建立 `Pre` 即可。如果下一步还依赖之前的结果，例如“继续处理先前持久化的那条 entry”，则使用以下固定证明接口：

```text
proof fn Resume<Rule: ResumeRule>(ctx, H0, c, H)
requires:
    Inv(c,H)
    H0 ⪯ H
    Rule::Past(ctx,H0)
    Rule::Check(ctx,H0,c,H)

ensures:
    Rule::NextPre(ctx,c,H)
{
    Rule::establish(ctx,H0,c,H);
}
```

`ResumeRule` 由具体业务依赖实例化，提供三个谓词及满足上述 contract 的 `establish` 证明：

| 参数或谓词 | 含义 |
|---|---|
| `ctx` | 本次业务的身份与已有结果，例如请求 ID、entry 索引或先前读到的值 |
| `H0` | 前一阶段实际建立事实时的历史快照 |
| `Past(ctx,H0)` | 前一阶段已经证明的事实 |
| `Check(ctx,H0,c,H)` | 当前需要补充的条件，由已证明的稳定性或当前实际检查建立 |
| `NextPre(ctx,c,H)` | 下一步操作所需的前提，作为其 `Pre` 的具体实例 |

`Resume` 是 proof fn，不执行业务操作，也不引入新的全局不变式。每个规则实例必须证明这些前提足以推出 `NextPre`，公共模板只转发该证明。`ctx` 和 `H0` 保存已有信息；阶段、进度等业务事实仍从日志推导。

调用位置是在重新取得访问权限后、使用旧结果之前：

```text
前一阶段：证明 Past(ctx,H0)，保存该历史的可信依据，再交还访问权限
后续阶段：取得当前 Inv → 建立 Check → 调用 Resume → 执行下一步 Step
```

两阶段的历史必须属于同一共享对象，`H0 ⪯ H` 由该对象的历史凭据及追加纪律建立。仅保存 `Ghost<Seq<E>>` 不会自动得到这个关系。`NextPre` 必须在当前保护范围内使用；若再次交还权限或跨过另一个可被干扰的步骤，就要重新建立所需前提。若求解器能直接推出下一步的条件，可以内联或省去这次 lemma 调用。

### 9.4 跨步骤关系的两种建立方式

**稳定性证明。** 选择所需事实 `P(ctx,H)` 和期间允许的历史关系 `R(H0,H)`，证明：

```text
proof fn Stable(ctx,H0,H)
requires:
    P(ctx,H0)
    R(H0,H)
ensures:
    P(ctx,H)
```

这条规则的使用依据分为三部分：

1. **局部遵守**：所有可能介入的操作，其效果 contract 都满足所用关系，或由明确的组件 contract 保证。
2. **干扰可组合**：关系具有自反性和传递性，或使用其自反传递闭包，覆盖零次或任意有限次介入。
3. **事实稳定**：证明所需的 `Stable` 实例，将旧事实带到当前历史。

这三部分只针对实际需要的关系。历史前缀及其传递性可以统一复用；更强的“只允许查询”等关系需要权限或操作 contract 支持，不能由调用者自行假设。若仅凭 `Inv`、`H0 ⪯ H` 和 `Past` 就能推出 `NextPre`，`Check` 可以取 `true`；否则，所需的额外关系或由其推导的当前事实应写入 `Check`，并在调用处证明。

**当前检查。** 对不能保证稳定的条件，代码在当前保护范围内重新读取、比较或检查，再证明检查成功满足 `Check`。检查失败时，继续验证实现的重试、放弃或错误分支。这里也有固定的 `Resume` contract，只是其条件由当前检查建立，而不是要求旧值一直不变。

例如，在逻辑条目只追加的服务中，persist 后再 ack 可以这样实例化：

| 项目 | 实例 |
|---|---|
| `ctx` | 条目索引 `k` 和值 `v` |
| `Past` | 前一阶段已经证明第 `k` 条目是持久化的 `v` |
| 稳定关系 | 允许的追加不删除或改写已有逻辑条目，因此当前第 `k` 条目仍为 `v` |
| `Check` | 当前尚未发送 `Ack(k)` |
| `NextPre` | 可以确认当前的第 `k` 条目 |

其他线程可以追加新条目；无需证明整个数据序列不变。若其他线程也可能确认 `k`，则“尚未确认”需要当前检查或独占确认权限。单凭日志中已有 Persist 记录，不能推出后者。类似地，只有 `fetch_max` 更新的共享时间戳可以保留 `max_ts ≥ t`，一般不能保留 `max_ts = t`。

### 9.5 组合、模块边界与已有实现

从初态建立 `Inv` 后，各步的保持和准确追加保证交接序列中的状态与同一份历史持续对应。每次 `Close` 仍履行原关闭 contract，§5 的公共定理仍解释已闭合部分；对外发布仍须满足 §5.3 的观察要求。同步边界本身不要求关闭整个日志。

模块可以先在明确的外部 contract 下独立验证。例如，事务核心依赖准确的 snapshot 和相关 key 的访问保证，证明输出批次及结果；外围随后证明这些前提在调用和应用阶段成立，并正确连接提交、应用及回复。假设应描述外部机制提供的具体保证，模块内部的冲突判断和生成效果仍由代码证明。外围结论匹配原 contract 后，核心证明可以复用。

现有 [concurrent_framework.rs](../../../experiments/ghost-log/contract-example/concurrent_framework.rs) 的 `operation` 描述“允许的干扰之后准确追加本步事件”，`operations` 组合多次追加，可以位于一个或多个临界区；[concurrent_rules.rs](../../../experiments/ghost-log/contract-example/concurrent_rules.rs) 的 `query_interference` 是稳定性证明的具体实例。§10 的单写者设计用历史凭据保证 query-only 干扰，因而能恢复旧的数据和 Ack 事实。这是该实现选定的关系，不是框架要求所有并发程序都保持这些字段不变。

### 9.6 整段记录与分步记录

**细粒度并发不必然需要事件交换。** 可以先选择满足访问和观察契约的记录粒度，再决定如何关闭：

| 记录方式 | 临界区与日志的关系 | 日志到 spec 的证明 |
|---|---|---|
| 解锁时一次追加整个 `Δ` | 临界区可以重叠，但其他线程的记录不能插入这次 `Δ` 内部 | 若 `Δ` 已构成合法动作段，直接分段、关闭，再按追加顺序组合 |
| 一次操作分多次追加效果 | 其他线程可以在各次追加之间记录，形成交错 | 若需要整理动作段，证明 `Exchange` 前提，重排后复用 `Segment/Close` |

整段记录适用于中间修改仍由当前线程独占、尚未被其他线程或外部观察的情况。在解锁时，以当前全量日志为起点，证明整个 `Δ` 的效果合法、与真实数据和结果对应，并保持输入输出及依赖顺序。§12 的单行 exchange 就采用这种方式；代码仍然并发执行，证明无需逐次记录临界区内部的写入。

若中间效果已经通过消息、共享数据或返回值对外可见，就需要在相应边界记录和解释，不能仅靠最后恢复 coupling 覆盖这些观察。操作跨多次临界区时，也要为每次交接恢复局部关系；跨步骤的业务依赖继续按 §9.3–9.4 处理。

整段追加只保证外部记录不会插入该 `Δ`，不自动保证 `Δ` 已对应完整动作。例如 batch 内部仍可能需要原有的展开或重排证明。分步记录也不自动要求交换；需要交换时，沿用 §4.2 的规则，并在具体前缀下证明可交换条件。记录方式不改变两大义务或 `LogInv` 的组合定理。

## 10. 已验证的并发实例：单写者与查询线程

**普通函数保持原 Inv；锁在交接时提供并恢复它。本例通过历史凭据约束两次写操作之间的干扰，从日志恢复后续操作所需的事实。**

### 10.1 保留原版函数 contract

并发实例直接使用 [implementation.rs](../../../experiments/ghost-log/contract-example/implementation.rs) 的 Server。原版 Inv、persist/reply/ack/deliver、snapshot/recovery 和公共 Close/组合证明均未修改。[batch.rs](../../../experiments/ghost-log/contract-example/batch.rs) 为同一个 Server 增加任意大小的 persist_batch，仍采用：

```text
requires Inv(c,H) ∧ 操作前提
ensures  Inv(c',H') ∧ H' = H + 本次操作的事件
```

整批 persist 在一次持锁调用内完成，随后每条 Ack 分别加锁。查询可插入各次临界区之间，不能观察部分 batch。

### 10.2 一个 LockInv 和固定的释放 contract

[concurrent_lock.rs](../../../experiments/ghost-log/contract-example/concurrent_lock.rs) 将 Server 放入 Arc<RwLock<…>>。设 H 为当前完整 log，L 为写线程上次交还的完整历史：

```text
QueryInterference(L,H) = L ⪯ H
                         ∧ H 在 L 之后只增加 SendReply/Close

LockInv(c,H,L) = Server::Inv(c,H) ∧ Ready(c)
               ∧ QueryInterference(L,H)
               ∧ 配对历史凭据属于当前共享对象
```

Ready 保留原版正常服务操作的调用前提；并发例子没有 crash/recovery。任何 Close 仍须先由原框架认证。LockInv 不增加 Ack 顺序约束，也不规定何时必须关闭日志。

```text
acquire：取得当前 c、H 和 LockInv
execute：调用普通实现函数，追加实际效果
release：恢复 LockInv，并证明 acquired_H ⪯ H'
```

所有线程使用同一个 release contract。Guard 将真正取得锁时的 acquired_H 与底层锁句柄封装在私有字段中，防止替换采集历史来绕过前缀要求。

### 10.3 无需单独的 ThreadInv

跨锁凭据直接使用 vstd 的 GhostVarAuth<Seq<Event>> / GhostVar<Seq<Event>>，配对值均为 L。锁内保存前者，写线程的 Session 持有后者。只有同时持有两边才能更新配对值；没有自定义资源代数或第二份业务进度。

查询只增加查询记录，保留配对值 L，并通过 QueryInterference 的传递性恢复 LockInv。写线程加锁后先由标准 agree 恢复配对值相等，得到 QueryInterference(L,H)；释放前将配对值一起推进为当前 H'。

没有单独的 ThreadInv(L)。query_interference 从 QueryInterference(L,H) 推导数据序列、Ack 集合与接收序列不变；这是事件回放的性质，无需另外提供 Valid(L)。事件合法性、具体状态与历史的一致性仍由锁内 Inv 保证。Session 的自动类型不变式仅检查配对凭据与共享对象身份相符，不包含协议、进度或关闭条件。

[concurrent.rs](../../../experiments/ghost-log/contract-example/concurrent.rs) 的单临界区业务接口使用同一个模板：

```text
requires 操作前提
ensures  服务标识不变
         operation(L,L',delta,queries)
         返回值约束（如果有）

operation(L,L',delta,queries)
    = ∃H. QueryInterference(L,H) ∧ L' = H + delta
```

persist 的前提是容量足够，delta 为 PersistEvents(batch)；ack 的前提与原版相同，为确认一个已持久化且尚未确认的条目，delta 为 [SendAck(index)]。Inv 在 acquire/release 接口中集中提供和恢复，不要求调用者维护快照的 Valid/LogInv 或额外进度谓词。

entries、Ack 集合、received 的变化通过 persist_effect/ack_effect 从日志关系推导，供调用者按需使用。它们是独立证明的推论，不再作为 exec 后置条件逐项重复，也没有增加 ghost 状态。

多个临界区的函数使用 operation 的顺序组合 operations(L,L',steps,queries)：每一步前可出现允许的干扰，每步自己的事件保持连续。Session::append 的 steps 为整批 Persist 及每条单独的 Ack；operations_one 和 operations_push 证明组合，append_effect 从组合后的历史推导数据和确认结果。因此无需假设所有 Ack 连续发生，也不把函数整体当作一个临界区。

query 不持有写线程的历史凭据，其效果由锁内原版 reply 的 contract 证明，并遵守统一 release 义务。finish 是最终观察边界，继续直接保证完整输出与 spec 执行的对应关系。

### 10.4 Ack 和 Close 的策略可以独立选择

Session::append 在局部循环中按序发送 Ack；该流程的循环不变式不进入 LockInv。公开 ack 接口允许任意合法顺序，out_of_order_ack_witness 验证 Ack(2)、Query、Ack(1) 的完整执行。

普通操作都允许留下开放尾部，即使全部 Ack 已发出。全部线程 join 后，finish 才将当前开放尾部交给 close_complete，随后复用原版 deliver/certificate 交付真实发送队列并构造 spec 执行。Close 之前不交付消息，符合原例的观察纪律。

normalize(s,U) 仍对任意长度的合法效果序列构造动作路径。Persist 对应 Append，SendReply 对应 Query，Receive 对应 Deliver；SendAck 不另增动作。若起点已有条目均已确认，实际回放为 x，见证终态为 t，则：

```text
t.entries  = x.entries
t.received = x.received
t.sent     = x.sent ∪ { Ack(i) | 1 ≤ i ≤ len(x.entries) }
```

实际 Ack 补齐时两边状态相等，close_complete 将路径交给原有 close_with_path。这个证明不依赖 Ack 的发送顺序，不枚举查询位置，也不要求每次解锁就关闭日志。

### 10.5 完整结论与验证

统一 release contract 保证有限交接序列中，各状态保持 Valid/LogInv，日志只增。[concurrent_framework.rs](../../../experiments/ghost-log/contract-example/concurrent_framework.rs) 证明前缀、允许干扰及调度的公共组合定理。

run 实际启动一个写线程和两个查询线程。完成的 Session 通过 join 返回，主线程在全部 join 后交付实际消息队列。后置条件继续绑定完整输入数据、实际镜像、完整接收序列、合法 spec 执行及全部输入条目的 Ack；没有增加额外的正常执行失败分支。batch_sequence 另证同一 Server 连续处理任意多个不同大小的 batch。

本节实例使用原有内存存储/网络模型与闭合后交付纪律。多写者扩展见 §11；跨锁对象、锁外 I/O、原子内存序及活性仍不在已验证实例范围内。复现命令与实际结果见实验 [README](../../../experiments/ghost-log/contract-example/README.md)。


## 11. 已验证的多写者实例：前缀凭据、按需 Resume 与 join 汇总

[multiwriter.rs](../../../experiments/ghost-log/contract-example/multiwriter.rs) 扩展同一个 Server，原顺序代码和 §10 的单写者实例均保留。`run(left,right,rounds)` 启动两个追加线程和一个查询线程。每个写者一次持锁写入任意大小的 batch，再逐条加锁确认；两个写者及查询可以在临界区之间任意交错。空 batch 和内容相同的 batch 均受支持。

### 11.1 基础 contract 不变

普通函数仍保持原版 `Server::Inv` 并准确记录效果。外层线程通过统一的 acquire/release 取得和恢复它，使用同一个 `operation` contract：

```text
operation(L,L',Δ,any_event)
    = ∃H_acq. L ⪯ H_acq ∧ L' = H_acq ++ Δ
```

`any_event` 不限制其他线程追加的事件类型；当前状态的合法性仍由锁内 Inv 保证。它不授权任意修改状态或伪造事件。L、L' 是该调用者掌握的历史快照，其他线程可以在函数返回之前继续推进共享日志。

| 操作 | 操作前提 | 精确效果 Δ | 返回结果 |
|---|---|---|---|
| `persist(batch,credits)` | 持有与 batch 长度相等、属于该对象的容量权限 | `PersistEvents(batch)` | 本次实际分配的区间及其历史凭据 |
| `ack_if_needed(past,index)` | past 属于该对象，且当时已有该条目 | 实际发送时为 `[SendAck(index)]`，已发送时为空 | 是否由本次调用发送 |
| `append(batch,credits)` | 同 persist | 用 `operations` 组合 persist 和每次条件 Ack | 本 batch 的区间、内容和完成历史 |

persist 的起点取自取得锁后的当前状态，不再等于线程旧快照中的条目数。append 的循环只跟踪本 batch 已确认的区间，不要求其他写者的 batch 完成，也不要求整个共享序列保持不变。

### 11.2 可复制的前缀凭据

[history_resource.rs](../../../experiments/ghost-log/contract-example/history_resource.rs) 用 vstd 的持久集合资源封装通用历史接口：

```text
snapshot(authority(H)) -> Prefix(H)
duplicate(Prefix(H0))  -> Prefix(H0)
advance(authority(H),H') requires H ⪯ H'
resume(authority(H),Prefix(H0)) ensures H0 ⪯ H
```

authority 的集合恰好是 H 的所有前缀，凭据是该集合的持久单元素资源。扩展日志只增加前缀，旧凭据可以复制并交给不同线程。重新加锁时，凭据与同一 authority 的关联提供真实的前缀关系；一个普通 ghost 序列不能冒充它。此封装复用 vstd 的资源实现，不新增可信假设。

[multiwriter_lock.rs](../../../experiments/ghost-log/contract-example/multiwriter_lock.rs) 在 acquire 时提供 Inv 和当前权威历史。release 检查当前状态保持 Inv、取得时的历史仍为前缀，再推进 authority 并返回新的前缀凭据。所有写者与查询采用同一个接口，锁不变式没有 query-only 的限制。

### 11.3 稳定性和当前检查分别承担什么

[concurrent_framework.rs](../../../experiments/ghost-log/contract-example/concurrent_framework.rs) 实现泛型 `ResumeRule` 和 `resume`。关联类型允许不同的状态、事件和业务上下文；每个实例必须实现 `establish`，证明 Past、Check、当前 Inv 及历史前缀能够推出 NextPre。

[multiwriter_rules.rs](../../../experiments/ghost-log/contract-example/multiwriter_rules.rs) 提供本服务的实例：

- `stable` 根据事件语义证明已有逻辑条目不被改写、已发送消息不被移除。日志前缀本身不蕴含这些状态性质。
- `stable_batch` 将本 batch 的内容和已完成 Ack 带到扩展后的历史，允许其他线程追加任意数量的新条目和 Ack。
- `AckRule` 的 Past 是条目已经存在，Check 是当前尚未发送该 Ack，NextPre 是原版 `Server::ack` 的业务前提。

`ack_if_needed` 在锁内扫描实际发送队列。若 Ack 尚未发送，调用 `resume::<AckRule>` 后执行原版 ack；若已经发送，则不再发送，也不追加 SendAck。两个分支都恢复同一个 Inv，并准确记录实际效果。这里没有给写者独占 Ack 权限，另一个线程可以帮助确认同一条目。

`contended_ack` 另外启动两个线程竞争确认同一条 entry，避免仅以不相交的 batch 掩盖当前检查分支。它也生成完整的 spec 执行证书；运行测试另外检查恰好一个调用返回“本次发送”，另一个跳过重复确认。

### 11.4 join 后从各 batch 推出全局完成

每个写者返回 `Completed`，只保证自己的区间内容正确且该区间的 Ack 全部发出。该事实在其他写者追加后仍然成立。全局 complete 由 `finish` 在重新取得锁后汇总得出，不作为写线程的前置或后置要求。

汇总还需要证明这些区间覆盖全部条目。本例使用两种权限资源，均不保存独立业务进度：

1. **区间所有权。** 锁中的 vstd `GhostISetAuth` 恰好表示 `[0,len(replay(H).entries))`。每次 persist 扩展这个集合，并返回新分配区间的独占凭据。因此不同 batch 的区间不能重叠。该凭据用于归属和汇总，不限制谁可以发送 Ack。
2. **容量权限。** [entry_credits.rs](../../../experiments/ghost-log/contract-example/entry_credits.rs) 实现一个有界加法 PCM。服务初始分配 `usize::MAX` 个权限，调用者为各 batch 分出相应数量，并保留未使用部分。锁持有的已使用数量始终等于 `len(replay(H).entries)`。persist 将自己的份额移入锁，证明当前真实长度加 batch 长度不会溢出。

最终，保留的未使用权限给出当前条目数不超过两个 batch 的总长度；不相交的两个区间具有这个总长度，因而覆盖全部条目。`joined_complete` 将覆盖关系与各区间的完成事实组合，推出全局 complete，并证明最终序列是 `left ++ right` 或 `right ++ left`。

这些资源表达容量和区间的线性权限。状态侧对应的值都由 H 推导，没有额外的 progress、阶段标志或 Ack 计数器。容量与覆盖证明服务于本例“全部输入均已完成”的结论，不是每个 Resume 都必须携带的额外条件。

### 11.5 关闭、输出与适用范围

`finish` 汇总后调用普通函数 `publish`。该函数保持原 Inv，复用原有 `close_complete`、`deliver` 和 `certificate`，得到完整实际接收序列与合法 spec 执行。`run` 的成功后置条件包含实际镜像、全部输入条目、所有 Ack 和完整观察历史；两种 batch 顺序都允许。除了线程 join 失败，没有引入“检查不通过就放弃证明”的正常失败分支。

历史资源、锁接口、persist 和条件 Ack 支持多个写者；当前端到端 harness 和覆盖汇总引理针对两个 batch。原有存储/网络模型以及闭合后交付纪律不变。这个 batching 实例仍使用同一把锁；行级锁与共享日志的独立实例见 §12。复现命令、当前验证结果与负例见实验 [README](../../../experiments/ghost-log/contract-example/README.md)。

## 12. 已验证的细粒度并发：行锁与一条共享日志

**保护数据的粒度与解释执行的粒度可以不同。** [table.rs](../../../experiments/ghost-log/contract-example/table.rs) 实现任意长度、固定成员的 table，每行一个锁，整个表只有一份权威 ghost 日志。两个线程可以同时持有不同的行锁。运行时没有全表锁，也没有为了日志新增全局原子计数器。

### 12.1 行权限与日志权限分别交接

运行时，一行包含普通 `u64` 数据和一个 `SeqCst` 锁位。锁通过 vstd 的 `PCell` 和原子操作实现并验证，没有新增可信包装。

证明中，各行锁保存该行的内存权限和逻辑 key 的独占 token；共享 `AtomicInvariant` 保存 `HistoryAuth` 和一个 `GhostMapAuth`。后者始终满足：

```text
GhostMapAuth.value = replay(initial, H).rows
```

这个 map 是权限资源的权威视图，其内容完全由日志决定。它不能独立推进业务状态。

未持锁时，行内真实数据等于该行 token 的值。取得锁后，线程可以修改这行数据，token 暂时保留此前已提交的值。未提交的新值只能由持锁者访问。别的线程可以提交其他行，但没有本行 token 就不能改变本行的已提交解释。

因此 `Couple` 分布在共享日志、行锁和持锁者的权限中。一个行锁只开放对应部分；共享日志不变式仍需在每次原子打开后恢复。不能把整个 `Inv` 在一行的临界区内任意破坏。

在取得和归还行权限的边界，这些资源共同给出 `view(c[k])=replay(initial,H).rows[k]`。持锁者只需证明这一行的对应关系；其他行的记录允许改变全量日志，但不会改变它持有的 key。这里比较的是全量回放的一行，不能用没有起始状态的 `replay(Δ)` 代替。

### 12.2 解锁时一次追加整个 Δ

本例在行锁的释放 store 中一次追加 `Δ=[Exchange(key,old,new),Close]`。`old` 来自取得锁后实际读取的数据，`new` 来自归还前的真实行内容。追加证明先用行 token 与权威 map 的一致性证明旧值正确，再更新 token 和共享日志，最后归还行资源。

这种记录方式成立，是因为临界区内部只修改独占行，其他线程看不到中间值，返回结果也在追加之后交出。不同临界区可以重叠，但各自的 `Δ` 在日志中连续排列；没有把真实代码改成串行，也没有要求其他线程停止执行。

固定接口为：

```text
acquire(k) -> guard
    获得行 k 的访问权限、行不变式，以及历史前缀凭据 H_acq

read / write(k, guard)
    仅访问行 k，保持 guard 的归属；局部修改尚未提交

release(k, guard) -> receipt
    在 unlock 的原子点取得当前权威历史 H_commit
    凭据证明 H_acq ⪯ H_commit
    权限证明本行旧值仍与 replay(H_commit) 一致
    保持 Inv，精确追加 Δ，证明本次 Close
    返回可信前缀 receipt，H_receipt = H_commit ++ Δ
```

外层契约复用 §11 的 `operation`：

```text
operation(H_acq, H_receipt, Δ, allowed)
    = ∃H_commit.
        Interference(H_acq,H_commit,allowed)
        ∧ H_receipt = H_commit ++ Δ
```

本例允许其他行任意提交。行 token 保证当前 key 的一致性，不需要逐一列举其他线程的代码。返回的 receipt 是提交时的前缀凭据；函数返回前，其他线程还可能继续追加，不能把 receipt 当成返回瞬间完整的全局历史。

每次共享日志追加必须由实际同步操作或已验证的逻辑原子接口支持；本例使用 unlock store。若另一个实现需要在一次临界区内多次记录，可以按 §9.6 用 `operations` 组合这些追加；当前 table 实例每次解锁只追加一整段。

### 12.3 同一条历史解释各线程的真实结果

[table_model.rs](../../../experiments/ghost-log/contract-example/table_model.rs) 的 spec 是按 key 执行 exchange，返回该 key 原值。每次提交准确记录一次 exchange，并复用 `framework::close_with_path` 关闭；`LogInv` 和闭合前缀组合定理不变。

每次 `Δ` 已经对应一个完整 spec 动作，因此这里直接按追加顺序得到合法串行执行，没有调用 swap。模型中的 `Exchange` 是事件名；它还向有序 `replies` 序列追加结果，所以不同 key 的两个完整事件也不能直接交换。该模型保留实际记录顺序，无需为证明调整回复语义。

`checkpoint` 在一个锁位的原子 load 上读取共享 ghost 历史，不取得任何行锁。`HistoryAuth::resume_all` 将任意有限集合的历史凭据带到这个共同前缀。随后，原有组合定理给出一条合法 spec 执行，包含各个真实返回结果的记录。

[table_examples.rs](../../../experiments/ghost-log/contract-example/table_examples.rs) 把验证驱动与 table API 分开：`run` 启动两个真实线程，允许相同或不同的 key；`overlapping` 同时持有两个不同行的锁，让一行在另一行仍持锁且已有局部修改时提交。二者都证明实际返回值属于同一条已认证历史。API 和初始化证明不限制为两个 tuple；两个线程只是当前驱动的规模。

### 12.4 复用点与范围

复用的是 `Inv` 保持、精确记录、`Close`、日志组合和前缀凭据。新增的是分区权限，以及把局部更新接到共享日志的原子提交协议。业务不变式和 `Couple` 仍按数据结构实例化，不承诺换一种锁布局后原谓词逐字不变。

本例验证了细粒度 coupling，以及重叠临界区在解锁时整段记录后得到合法 spec 执行。它没有验证同一个临界区的多条效果记录与其他临界区交错后，再通过 swap 整理成段的路径。已有 batching 实例验证了重排规则，两者尚未在一个细粒度 table 实例中联合验证。

这个实例验证固定成员 table 的单行操作。跨 tuple 的事务原子性、共享索引、动态删除及内存回收需要对应的权限和依赖证明；不能由单行不变式自动推出。现有锁证明覆盖安全性，不声称证明无死锁或无饥饿。它与已有 batching/snapshot 实例共同检验框架的不同部分，尚未把这些优化全部合成一个 table 实现。
