# Ghost Log：连接实现与 TLA spec 的可验证中间层

> 设计文档，2026-08-06 初稿；2026-09-22 按项目实际收敛重写（去掉已裁决的未定项与已完成的
> "下一步"，把原路线图里仍有效的边界声明并入 §8）。机器验证的证据：`src/examples/deposit{,_batch,_settle}/`
> 与 `src/protocol/Raft/ghost_log*.rs`（方法层）、`src/ports/raftrs/`（真实实现上的全强度实例）。

## 1. 动机

**路线 A：spec → impl（tla-rs 原来做的）**。从 Verus TLA spec 生成实现加 refinement 证明。生成代码的
性能天花板是手工调优的 80–85%；手写代码量反而超过生成代码；`LNext`（事件循环 / 调度）在全部协议里
都在 `skip_functions` 中，"什么时候执行哪个动作"这一层不在验证范围内；规约被迫写得和实现一样具体，
抽象的收益消失，成本还在。

**路线 B：impl → spec 自动抽取**。原理上不通：log 是一条 behavior，state machine 是一组；guard 是
反事实的（"什么条件下可以发生"），任何 trace 里都没有这个信息。实测从 trace 反推表达式，少一条
翻译规则，action 数从 26 爆到 10,591。

**本方案**：spec 单独手写，实现里挂 ghost log，证明 log 精化 spec。关键是把"需要推理代码"的部分和
"纯 log 层推理"的部分分开：前者做成可逐条 discharge 的接口契约，后者做成一次性证明。

**这条路线买到了什么**：它没有让难的部分变简单，它让难的部分变成唯一剩下的部分。在此之前，
"refinement 证不出来"混杂着"形状不对"和"行为不对"两种原因；ghost log 消掉前者。

## 2. 核心思路

```
任意可解析、可运行的 Rust 实现  +  ghost log 插桩
              │
              │  P（三条接口契约，逐条 discharge，§4）
              ▼
        log 层：Recv / Send / Set，每段带 action 名标签
              │
              │  定理：∀ log 满足 P ⟹ log 精化 spec        ← 证一次，对实现全盲
              ▼
        手写的 Verus TLA spec
```

log 记什么：

```rust
enum Entry {
    Recv(src, Message),     // action 起点，提供 action 参数
    Set(Field, Value),      // 对协议状态的一次修改，记具体值
    Send(dst, Message),     // action 的输出
    Tick,                   // 自发动作的起点
    Close(label),           // 段闭合，贴 action 名
}
```

**不记控制逻辑。** action 名作为标签记录（给析取支提供 witness、诊断），guard 的条件不进 log。
理由见 §5.3。

## 3. 形式对应关系

**① `replay`**：因为 `Set(f, v)` 记具体值，抽象状态直接折叠出来：

```rust
spec fn replay(log: Seq<Entry>) -> LState
    decreases log.len()
{
    if log.len() == 0 { LInitState() }
    else {
        let s = replay(log.drop_last());
        match log.last() { Entry::Set(f, v) => s.update(f, v), _ => s }
    }
}
```

**② 分段**：平坦的 log 切成 action。边界 = `Recv` 或 `Tick`，段尾 = `Close`。

```
log:  Recv(m1) Set(term,5) Set(vote,2) Send(m2) Close | Recv(m3) Set(...) Close | Tick Set(...) Close
      └───────────── 一个 action ───────────────────┘
```

**③ 耦合不变量**：把 log 钉在现实上，否则 log 可以是纯虚构：

```rust
spec fn coupled(self) -> bool { alpha(self) == replay(self.log@) }
```

| log 里的东西 | spec 里的对应 |
|---|---|
| 一段 | 一个 action |
| `Recv(m)` | action 的参数 |
| `Set(f, v)` × N | `s → s_` 的更新 |
| `Send(m')` × K | `sent_packets` |
| `replay(log.take(b))` | 段起止的抽象状态 |

**Refinement 定理**：实现运行产生 ghost log L，则 `LInit(replay(L.take(0)), c)` 且对每对相邻边界
`LNext(replay(L.take(b_i)), replay(L.take(b_{i+1})), c)`。

**变成归纳不变量**：Verus 只能逐函数证 `requires/ensures`，所以

```rust
spec fn inv(self) -> bool {
    &&& alpha(self) == replay(self.log@)                        // 耦合
    &&& refines(self.log@.take(last_boundary(self.log@)))       // 只要求【已闭合】的段
}
```

最后一行是关键：只对已闭合的 action 要求精化，正在进行中的段不作要求，否则中途状态无法满足不变量。
每个函数挂 `requires old(self).inv() ensures self.inv()`，归纳假设成立 → 逐函数放电 → 全局定理成立。

**逐函数义务的形态**：一个函数闭合一个 action 时，要证 `LNext(replay(log.take(b)), replay(log'), c)`，
做法是选中一支、证 guard、update、sent。`update` 和 `sent` 是纯定义展开（SMT 自动完成），只有 guard
需要真正的推理，材料是代码点上的路径条件加耦合不变量把 `self.*` 翻译成 `replay(log).*`。

**组合**（A4）：N 份单节点证书 + 一个因果调度 ⇒ 分布式模型的合法行为 ⇒ 分布式安全不变量。
`ghost_log_compose.rs` 的 `theorem_compose`，见 `../raftrs/composition.md`。

## 4. 接口契约 P

| | 内容 | 保证手段 | 盲区 |
|---|---|---|---|
| **①** | **良构**：分段正确、每段带 action 名 | 类型化的 ghost 操作（`open_recv` / `ghost_set` / `ghost_send` / `close_seg`）+ `wf` 不变量 | 嵌套调用、自发动作的边界规则须预先定死（raft-rs 上的纪律见 `../raftrs/coupling.md` §3） |
| **②** | **耦合**：每次改协议状态紧邻一条 log 追加 | `coupled` 进不变量，验证器强制 | 无（Verus 下 `&mut` 独占，写点可语法枚举） |
| **③** | **GuardsHold**：每段起点的抽象状态满足该 action 的 guard | ③c：Verus 证明，覆盖所有执行 | 无 |

③ 的两个降档通道（方法论层面保留，**本项目不执行**，2026-09-06 裁决）：③a 轻量静态分析（只跟踪标记
字段的符号执行，其余 Opaque，要求代码可解析而不要求可验证）、③b 运行时断言（`log_action()` 内求值
guard，不成立即 panic，覆盖实际跑到的路径，任何语言都能跑）。它们让同一份工件可以在不可 Verus 的
代码上得到"分析 + 检查"强度的结论；跨语言泛化时是主要载体（§8）。

## 5. log 买到了什么，没买到什么

**两个机制，别混淆**：α（抽象函数）剥离实现细节（HashMap → Map，忽略缓存 / 索引 / 计数器）；
ghost log 解耦粒度（一次函数调用 ≠ 一个 action）。

**粒度解耦具体买到**：一个函数可以闭合多个 action；一个函数可以不闭合任何 action（只追加 entry，由
调用者闭合）。第二条是关键：真实代码是 `step() → become_follower() → reset()` 三层都改状态，只有
最上层知道边界在哪；直接精化的 `ensures` 只关联 `old(self)` 和 `self` 两点，表达不了；带 log 可以。

**为什么控制逻辑不进 log**：guard 的可求值性来自 log（抽象状态 = replay(log)）；guard 的真值证明来自
代码点上的路径条件。实践负担：调用链上每一层 helper 的 `ensures` 必须够强，把事实带到 guard 求值点。

**没买到什么**：

| 优化类型 | log 解放了吗 | 靠谁 |
|---|---|---|
| 函数拆分 / 合并 / 内联、控制流重构、helper 调用链 | ✓ | log |
| 循环里做 N 个逻辑动作 | ✓ | log（BR2） |
| 辅助状态（缓存、索引、计数器、批处理缓冲） | ✓ | α |
| 数据结构替换（HashMap ↔ Map） | 部分 | α，需桥引理 |
| Verus 门槛（unsafe / async / trait object / 第三方 crate） | ✗ | 与 log 无关；raft-rs 上靠移植（`../raftrs/port-audit.md` §2） |
| 改变抽象行为的优化（批处理改变原子性） | ✗ | spec 必须允许 |
| 让 α 不再是当前状态函数的优化（`Ready` 模式） | 开放段 | 段跨调用背账，Close 时结算（`failure-patterns.md` 模式一） |

真实实现偏离 spec 的八类 pattern 与 log 的接法，见 `failure-patterns.md`。

## 6. 早期探针（2026-08，`experiments/ghost-log/`）

在未修改的 raft-rs 上以 90 行记录器加 `step()` 包装取得 62,373 条记录，标记 6 个标量字段。两条
留下来的结论：(1) 把 raft.rs 的 `can_vote` 一字不改抄下来当 guard，在 action **入口**状态上求值有
25.1% 不健全，在出口状态上 100% 满足；根因是 `step()` 在判断 `can_vote` 之前已经 `become_follower →
reset` 清了 `vote` / `leader_id`，guard 读的是 action 内部的中间状态，与入口隔了 75 行、三层调用。
这就是"一个函数不闭合 action"的最小实例，也是 §3 只对已闭合段要求精化的直接理由。(2) 按"读写标记
字段 + 收发消息"切片，raft.rs 2,966 行里只有 289 行（9.5%）落在切片内，154 个迭代器链只有 1 个、
202 个 unwrap 一个都没有；但只标标量时 Raft 三条最有价值的不变量（Log Matching、Leader Completeness、
State Machine Safety）一条都查不了。项目因此选择走 ③c 全证并把 `raft_log` 标进来，代价是移植。

## 7. 能声称什么 / 不能声称什么

本项目交付的是 ③c：raft-rs 端口的每一步都是 spec 允许的变迁（无界、机器验证），N 个节点加因果
调度 ⇒ RaftSafetyInvariant（无界、机器验证）。信任基：Storage 实现、宿主调验证过的入口、A5 之后
只剩两处容量 `debug_assert`，以及 `../raftrs/coupling.md` §5 列出的边界条件（每条要么在 `valid_incoming`
里判定，要么是文档化的宿主契约）。

不声称：实现完全正确（liveness 不证）；模型覆盖未标记的状态；抽象选对了（`α(self) == replay(log)`
证的是 log 忠实反映被标记的状态，不证标记对了字段——方法论上的答案是从要查的不变量反推该标什么）；
spec 允许的每一步代码都会做（fidelity，Specula 找到的活性 bug 属于这一类；可作为第三条杠杆，未排期）。

## 8. 边界与推迟

**目标与边界**：让已有的、任意结构的 SMR 实现能够被形式化验证，不要求它为验证而写。两段义务性质
不同：`code ↔ log` 是逐点局部义务，与代码形状无关；`log ↔ spec` 是纯 ghost 层推理，不知道代码是什么
语言写的，一次证明跨实现复用。搬得过去的是 `log ↔ spec` 那个定理，不是 `code ↔ log` 那半的"免费"。

**声明强度阶梯**（跨语言时必须写在标题里）：Rust + 可 Verus → 证明 / 证明；Rust 不可 Verus →
③a + ③b / 证明；Go / Java / C++ → ③b / 证明。第三行仍强于 trace validation（分段、replay、组合已被
定理一次证完，运行时只剩逐点局部断言），但是中等优势。

**泛化到其他语言的铁律**：注释声明 schema（哪些字段是协议状态、action 边界在哪），插桩产生 data。
注释是天然会悄悄变成谎言的东西；若 log 由注释产生，等于写了第二份实现且没有任何东西能证明两份一致。
首个非 Rust 目标不要选 etcd（`Ready` 模式 + goroutine 并发同时踩雷）。

**重排（swap / mover）**：`deposit_settle` 标本已落地显式 swap（mover 表、逐格挪动、数据锁序，
`failure-patterns.md` §3.3）。raft-rs 主线不需要它（单线程逐消息，写交错的中间没有可观察点）；
状态依赖的 guard（rely-guarantee 式稳定性）与多线程指令级交错仍推迟。

**其他推迟**：可观测副作用的投机执行；lease read 的时钟假设；crash / 持久化时序（Perennial 方向）。

## 参考

- Specula: Scaling formal specifications for autonomous model checking of system code. arXiv:2607.25333, 2026.
- Ding et al. Runtime Protocol Refinement Checking for Distributed Protocol Implementations. NSDI'25.
- Cirstea, Kuppe, Loillier, Merz. Validating Traces of Distributed Programs Against TLA+ Specifications. SEFM'24.
- Hawblitzel et al. IronFleet: Proving Practical Distributed Systems Correct. SOSP'15.
- Chang et al. Verifying vMVCC. OSDI'23.
- Lipton. Reduction: A Method of Proving Properties of Parallel Programs. CACM 1975.
- Lorch et al. Armada: Low-effort verification of high-performance concurrent programs. PLDI'20.
- Abadi, Lamport. The existence of refinement mappings. TCS 1991.
