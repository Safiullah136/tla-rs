# Contract framework：一个可执行、可验证的小例子

本例将 [contract framework](../../../docs/ghost-log/theory/contract-framework.md) 中的两大 obligation 落成 Verus 代码。一个追加服务先 batching，再 snapshot，最后 crash/recovery；所有操作维护同一个 `Couple` 和 `Inv`，通过同一套 `Segment/Close` 接口认证闭合区间。

多线程版本将实际数据和唯一的权威 log 放入 `Arc<RwLock<…>>`。原来的单写者加查询实例保留；新增 [multiwriter.rs](multiwriter.rs) 验证两个写者分别追加任意大小的 batch，查询和逐条 Ack 在临界区之间任意交错。

[table.rs](table.rs) 另行验证细粒度并发：每行一把锁，全表共用一条 ghost 日志，不同的行级临界区可以重叠，见 §4.6。

这验证的是框架能否实际组织这些证明。实验没有比较直接 refinement 的证明成本，也没有把三个 pattern 同时交错执行。

## 1. 先看完整路径

[examples.rs](examples.rs) 中的 `example()` 是完整、可执行且经过验证的调用路径：

```rust
let mut server = Server::new();
let mut batch = Vec::new();
batch.push(10);
batch.push(20);
examples::batch_scenario(&mut server, &batch, 1);
server.compact();
server.install();
server.stage(30);
server.crash();
server.load();
server.crash();   // Loading 阶段再次崩溃
server.load();
server.restore();
server.deliver(0);
server.deliver(1);
server.deliver(2);
```

`examples::batch_scenario(server, batch, limit)` 是顺序验证驱动。它选择“整批写入、一次查询、逐条 Ack、关闭日志”这个调用流程，参数覆盖任意大小的 batch，包括空 batch。服务提供的 `persist_batch/reply/ack` 各自在开放区间上保持 `Inv`；单线程和并发版本共用这些操作，调用者可以按各自契约组织其他执行顺序。

上面的 `[10,20]` 只是一次调用。其日志为 `Persist(10), Persist(20), SendReply(1,false), SendAck(1), SendAck(2)`，关闭证明给出合法路径 `Append(10); Append(20); Query(1)`，并在实际日志尾部追加 `Close`。函数的契约精确描述任意 batch 的数据、日志和消息序列，证明不限制 batch 长度，也不要求旧历史为空。

压缩把 RAM 表示从 `(0,0,[10,20])` 变为 `(2,30,[])`，逻辑序列仍是 `[10,20]`。`install` 将压缩镜像写入模型中的持久存储。私有 buffer 中的 `30` 没有提交或产生输出，崩溃时可以丢弃。恢复从持久镜像重新建立 RAM 表示，随后交付查询回复和两个 Ack。

例子的后置条件包含完整接收序列 `[Reply(1,false), Ack(1), Ack(2)]`，以及从 spec 初态到最终回放状态的合法动作序列。观察结论不是通过让接收历史保持为空得到的。

## 2. 两大 obligation 如何落地

所有相关实现函数都要求并保持：

```text
Inv(c) = Couple(c, c.log)
       ∧ Valid(init, c.log)
       ∧ LogInv(init, c.log)
```

原顺序实例没有额外请求或存储版本身份，辅助历史谓词 `I(H)=true`。§4 的 batching 并发实例复用该 Inv，跨锁使用历史凭据，不引入额外协议进度状态。行级 table 实例则按各行权限和共享日志的关系实例化耦合。

**第一层：同一个 `Couple`。** [implementation.rs](implementation.rs) 的 `Server::couple` 关联实际数据结构和整条日志的回放结果。它始终要求持久镜像表示完整逻辑序列，实际发送集合及接收序列与回放一致；其运行模式分支为：

| 模式 | 额外要求 |
|---|---|
| Ready | RAM 表示完整逻辑序列 |
| Down | 私有工作已清除；恢复依据仍来自持久镜像 |
| Loading | 加载结果等于持久镜像，并表示完整逻辑序列 |

[image.rs](image.rs) 证明真实 `Vec`、`base`、`sum` 更新保持 `ImageRep`。压缩的求和循环、镜像复制循环都经过验证。恢复代码从实际 `disk` 字段复制数据；ghost 历史没有被用于重建运行时数据。

**第二层：泛型规则与公共组合。** [framework.rs](framework.rs) 不出现任何追加服务的事件或存储类型：

| 接口 | 本例验证了什么 |
|---|---|
| `exchange` / `typed_swap` | 按事件类型选择交换规则，证明交换合法且完整回放状态相同 |
| `segment` | 按 label 类型选择规则，返回在当前上下文中认证的 `Act` 或 `Tau` 段 |
| `close` | 组合有限交换计划和任意数量的段，证明追加 `Close` 后保持 `LogInv` |
| `log_inv_append` | 追加不含 `Close` 的普通效果时，边界不变，已经认证的区间仍有效 |
| `closed_prefix_refines` | 从 `LogInv` 的相邻区间见证，构造整个闭合前缀的合法 spec 动作序列 |

`LogInv` 使用文档中的 `forall` 闭合区间、`exists` 动作序列定义。`boundaries(H)` 从日志内的 `Close` 标记导出，实现不另存边界序列。`close` 返回 `()`，证明当前整个开放尾部可以关闭；调用者随后追加标记。标记不改变回放，`couple_close` 据此证明本例的耦合保持，辅助谓词 `I(H)=true` 也保持。`CertifiedSegment` 的合法性由函数后置条件在指定前缀下保证，不能只凭一个普通结构体值就视为已认证。

[rules.rs](rules.rs) 提供服务效果的通用规则，包括交换实例、动作／停顿段，以及顺序与并发共用的 `normalize/close_complete`。`normalize` 对任意长度的合法效果序列构造 spec 执行；所有已写入条目都已发送 Ack 时，见证与实际回放状态一致，`close_complete` 将这份证据交给公共 `close_with_path`。规则不依赖 batch 大小、查询次数或写者数量。

[examples.rs](examples.rs) 的 `batch_scenario` 用循环不变式连接各个操作的契约，记录本轮已经确认的范围，并证明精确追加的日志和消息。先前的闭合历史给出旧条目已经确认、新索引尚未确认的事实；`reply` 的效果契约保证查询不改变条目和 Ack。这些业务事实均由日志回放得到。这个驱动的循环顺序和日志形状属于示例客户端，服务与框架不要求其他调用者采用同样的流程。

## 3. 三个 pattern 各自承担什么工作

| Pattern | 实现侧的主要证明 | 关闭方式 | 复用部分 |
|---|---|---|---|
| Batching | 整批持久化、回复与逐条确认准确记录，开放状态保持 `Couple` | 任意长度的 `normalize` 构造路径，`close_complete` 认证 | 顺序与并发共用效果规则、Close 和 LogInv |
| Snapshot | 压缩循环保持 `ImageRep` | `CompactLabel` 证明完整 spec 状态保持，关闭为 Tau | 相同 Close 和 LogInv |
| Recovery | 磁盘表示始终正确，加载结果来自磁盘，恢复建立 Ready 分支 | Install/Stage/Crash/Load/Restore 各关闭为 Tau | 相同 Close 和 LogInv |

因此，实例仍需证明表示关系、真实效果以及具体规则；把这些事实组成闭合前缀的合法执行，使用的是一份公共证明。新增 snapshot/recovery 时，batch 的交换和动作段实例不需要改变。

## 4. 最小并发扩展

并发实例与顺序实例共用 [implementation.rs](implementation.rs) 的 Server、`reply/ack`，以及 [batch.rs](batch.rs) 的 `persist_batch`。这些操作采用普通函数的 contract：

```text
requires Inv(c,H) ∧ 操作前提
ensures  Inv(c',H') ∧ H' = H + 本次操作的事件
```

### 4.1 一个锁不变式

[concurrent_lock.rs](concurrent_lock.rs) 将原版 Server 放入 `Arc<RwLock<…>>`。H 是当前 `server.log`，L 是写线程上次释放锁时的完整历史：

```text
LockInv(c,H,L) = Server::Inv(c,H)
               ∧ c.mode = Ready
               ∧ QueryInterference(L,H)
               ∧ 历史凭据属于这个共享对象

QueryInterference(L,H) = L 是 H 的前缀
                         ∧ H 在 L 之后只增加查询或认证的 Close
```

Ready 是原版 persist/reply/ack 的调用前提；本例没有并发 crash/recovery。这里没有额外的全局 Ack 顺序或闭合纪律，也不要求全部 Ack 发出后立即 Close。

所有线程使用同一个释放接口：

```text
acquire：取得当前 Server 和 LockInv
release：恢复 LockInv，并证明 acquired_H 是当前 H 的前缀
```

Guard 的采集历史与底层锁句柄封装在私有字段中，调用者不能把 acquired_H 换成一个更短的历史来绕过前缀要求。

### 4.2 跨锁只保留标准的历史凭据

[concurrent.rs](concurrent.rs) 的 Session 携带 Shared 和一份完整历史 L。权限实现直接使用 vstd 的 `GhostVarAuth<Seq<Event>>` / `GhostVar<Seq<Event>>`：两者值始终相等，只有同时持有两边才能更新。查询线程不持有 Session，可以追加查询记录并保持 L；写线程释放锁前把配对值一起更新为当前 H。

**没有 ThreadInv，也没有自定义资源代数、Writer 投影、Ack 计数器或阶段标志。** Session 的自动类型不变式仅检查凭据与共享对象的身份匹配，不包含新的协议正确性条件。

快照不需要独立维护 Valid/LogInv。写线程重新加锁时，配对凭据恢复 QueryInterference(L,H)。`query_interference` 仅从这一日志关系推导数据、Ack 集合和接收序列没有改变；查询回复可以增加。合法性与具体状态和 log 的一致性仍由锁内 Inv 保证。

### 4.3 统一的日志 contract，按需推导业务事实

`persist` 和 `ack` 使用相同模板：

```text
requires 操作前提
ensures  服务标识不变
         operation(L, L', 本次事件, queries)
         返回值约束（有返回值时）

operation(L,L',delta,queries)
    = ∃H. QueryInterference(L,H) ∧ L' = H + delta
```

persist 的操作前提是容量足够，事件是 PersistEvents(batch)，返回新条目的下标范围；ack 的操作前提是条目存在且尚未确认，事件是 [SendAck(index)]。原版 Inv 的共同义务由 acquire/release 的 contract 承担，没有为外层函数新增一套 Inv。

数据和消息效果从日志关系推导，不在 exec 后置条件中逐项重复。调用者需要时使用 [concurrent_rules.rs](concurrent_rules.rs) 中的 `persist_effect`、`ack_effect` 或 `append_effect`：

```text
before = session.history()                    // ghost 历史快照
session.persist(batch)                        // 得到日志效果
proof persist_effect(before, session.history(), batch)
                                               // 得到 entries、Ack、received 的变化
```

`append` 组合一次 persist 和每条 Ack 的临界区，因此使用 `operations(L,L',steps,queries)`。它是 `operation` 的顺序组合：每个临界区前都可插入查询，临界区自己的事件连续。`append_steps(batch,start,count)` 从参数计算这些事件组，没有新增可变进度状态。`operations_one` 和 `operations_push` 提供统一的单步与组合证明。

`query` 不持有写线程的历史凭据，其具体效果由锁内 Server::reply 的原版 contract 给出，并使用相同 release 义务。`finish` 是最终观察边界，保留对真实输出与合法 spec 执行的完整保证。

建议依次阅读 `Session::persist`、`Session::ack`、`Session::append`，再查看所需的派生引理。它们分别展示单临界区模板和多个临界区的组合。

### 4.4 Ack 顺序与 Close 时机不属于锁不变式

`Session::ack(index)` 使用原版 ack 的前提：index 对应已持久化条目，且尚未发送该 Ack。任意合法顺序均可；`out_of_order_ack_witness` 完整证明并运行 `Ack(2); Query; Ack(1)`。

`Session::append` 采用常见的按序发送循环。循环里使用的 Ack 前缀性质是客户端流程的局部循环不变式，不要求其他共享操作维护它。`batch_sequence` 对同一个 Server 连续处理任意多个不同大小的 batch。

所有正常操作都可以留下开放日志，包括全部 Ack 已发出时。全部线程 join 后，`Session::finish` 才调用 `close_complete` 认证当前开放尾部，再复用原版 `deliver` 和 `certificate` 交付实际发送队列、构造合法 spec 执行。`close_complete` 仍通过原有 `close_with_path`；其归纳证明支持任意数量和位置的查询及任意 batch 长度。

`run(batch,rounds)` 实际启动一个写线程和两个查询线程。整个 batch 一次持锁写入，每条 Ack 单独持锁。查询可插入 persist 前后以及各次 Ack 之间，不能观察半个 batch。返回证书仍绑定完整输入数据、实际镜像、完整接收序列及所有 Ack；没有增加新的正常执行失败分支。

[concurrent_framework.rs](concurrent_framework.rs) 提供通用的前缀、干扰、效果追加及有限调度组合证明。顺序与并发实例共用同一份 Inv、Close、LogInv；`concurrent_rules.rs` 只组织跨窗口关系，并复用 `rules.rs` 的关闭证明。

### 4.5 多写者：同一个 Step，按需 Resume

[multiwriter.rs](multiwriter.rs) 使用同一个原版 Server、Inv 和 Close 证明。建议先读 `Client::persist`、`Client::ack_if_needed`，再读 `Client::append`、`finish` 和 `run`。

- 每个临界区取得 Inv、准确追加本次 Δ、恢复 Inv。`operation` 的干扰不再限制为 query-only，`operations` 仍负责组合多个临界区。
- `persist` 在锁内确定本次 batch 的实际区间。线程只证明这个区间的内容和完成情况，不要求整个共享序列或 Ack 集合不变。
- [history_resource.rs](history_resource.rs) 使用 vstd 的持久集合资源提供可复制的前缀凭据。重新加锁时，凭据证明旧历史是当前历史的前缀。
- [multiwriter_rules.rs](multiwriter_rules.rs) 的 `stable_batch` 保留条目内容和已发送 Ack。对于“尚未 Ack”这样的不稳定条件，代码在锁内检查实际发送队列，再通过公共 `resume::<AckRule>` 建立下一步前提。已发送时跳过，准确效果为 `Δ=[]`。
- `finish` 将两个 batch 的完成事实带到当前历史，证明区间覆盖全部条目后得出全局 complete，再调用 `publish` 复用原版 Close 和输出证明。

为了完整证明容量安全和最终覆盖，锁还维护与日志对应的权限资源。区间集合恰好是 `[0,len(replay(H).entries))`，每个 batch 持有新分配区间的独占凭据，用于证明区间不重叠；[entry_credits.rs](entry_credits.rs) 的容量份额在 persist 时移入锁，其已使用数量恰好等于日志回放的条目数。主线程保留的未使用份额给出最终长度上界，与区间不重叠一起证明覆盖。它们是权限凭据，没有新增独立业务 progress、阶段或 Ack 计数器；区间凭据也不限制谁能够发送 Ack。

`run(left,right,rounds)` 实际启动两个写者和一个查询线程。成功后置条件允许 `left ++ right` 和 `right ++ left`，并包含实际镜像、完整接收序列、所有条目的 Ack 和合法 spec 执行。唯一的显式失败分支仍是线程 join 失败。

`contended_ack` 另证两个线程可以竞争确认同一条 entry，并输出该执行的证书。运行检查验证两个调用恰好一个发送、一个跳过。正例还验证持有已经确认的历史凭据时，再调用必然跳过重复确认。

公共前缀资源、锁接口及业务操作不限制写者数量；当前 harness 和覆盖汇总引理针对两个 batch。完整 contract 说明见 [framework §11](../../../docs/ghost-log/theory/contract-framework.md#11-已验证的多写者实例前缀凭据按需-resume-与-join-汇总)。

### 4.6 行级锁与一条全局日志

[table.rs](table.rs) 使用任意长度的固定成员 table，每行一个锁，全表共用一份权威 ghost 日志。它没有运行时全表锁，也没有全局日志计数器。运行时锁由 vstd 的 `PCell` 和 `SeqCst` 原子操作实现并验证，沿用 vstd 的可信基础，没有新增可信包装。

各行锁交出该行的内存权限和逻辑 key 的独占 token。共享 `AtomicInvariant` 保存日志 authority 及权限 map，map 的值始终等于日志回放得到的 table。持锁者可以先做行内修改；在该行的 unlock store 中，证明旧值正确，准确记录新值，完成 `Close`，再归还行权限。其他行可以在整个持锁期间继续提交。

这使 coupling 的维护细化到单行：权限交接时，真实行 `k` 的值等于全量日志回放中的 `rows[k]`。本次 `Δ` 描述这行的变化，需要从原值出发解释；它不是另一份局部日志，也不能单独提供当前行的完整状态。

`Table::release` 在解锁时一次追加整个 `Δ=[Exchange(key,old,new),Close]`，复用原有 `operation` 模板：取得行锁时的历史是追加前历史的前缀，此次追加只包含自己的 Δ。线程得到的是一个可信历史前缀，而不是对函数返回时全局状态的独占快照。

[table_model.rs](table_model.rs) 的 spec 是单行 exchange，包含返回旧值的观察。`read/write` 是临界区内部 helper。每次提交复用 `framework::close_with_path`，`checkpoint` 则把任意有限集合的历史凭据汇总到同一条合法历史，使用新增的 `HistoryAuth::resume_all`。

**临界区执行可以重叠，各自的 Δ 在日志中保持连续。** 中间行值由持锁者独占，结果在记录之后返回，因此可以在解锁时整段记录。每个 Δ 已是完整动作，证明直接按追加顺序组合，没有使用 swap。事件名 `Exchange` 表示单行更新，并不是日志交换规则；不同 key 的事件都追加有序回复，不能仅凭 key 不同就交换。

[table_examples.rs](table_examples.rs) 单独放验证驱动：

- `run` 启动两个线程，允许同 key 争抢或不同 key 并发，证明两个实际返回值属于同一条已认证历史。
- `overlapping` 同时持有两行的锁。第一行已有局部修改时，第二行提交并解锁，然后第一行再提交。它直接检验持锁期间的全局日志干扰。
- 驱动使用两个操作；table、行权限和日志协议没有这个数量限制。

这是细粒度并发的独立实例；原有 batching/snapshot 实现继续保留。它验证局部 coupling 和整段追加，尚未联合验证细粒度临界区内多次记录、记录之间交错并经 swap 分段的路径。跨行事务、共享索引及动态删除需要对应的权限与依赖证明。详细契约见 [framework §12](../../../docs/ghost-log/theory/contract-framework.md#12-已验证的细粒度并发行锁与一条共享日志)。

## 5. 运行与负例

```bash
export VERUS_BIN=/path/to/verus
./verify.sh
./run.sh
python3 check_mutations.py
```

当前工作环境可设置 `VERUS_BIN=/home/users/zihao/.local/verus-shim/verus-1004`。脚本均使用 `--no-cheating`；本例没有 `assume`、`admit`、`external_body` 或 `unsafe`。并发部分使用 Verus/vstd 的线程、Arc 和锁契约，没有新增可信包装。`run.sh` 在临时目录编译并运行，结束后删除产物。

使用 Verus `0.2026.10.04.fc7d32e` 的实际结果：

```text
verification results:: 182 verified, 0 errors
recovered image: base=2, sum=30, tail_len=0
received: Reply(1, false)
received: Ack(1)
received: Ack(2)
sequential: 8 arbitrary-size batches passed, including empty batches and recovery between batches
concurrent: 80 runs passed, batch sizes 0/1/2/7/64, up to 256 queries/run
successive batches: 0/1/4/11 batches passed on the same service
unordered Acks and deferred Close passed
open handoff: queries between batch persistence and individual Acks passed
multiwriter: 84 interleaving runs passed; empty, unequal, and equal batches
contended Ack: 64 runs passed, exactly one sender and one skipped duplicate
fine-grained table: 224 threaded runs; overlapping row windows and repeated histories passed
```

负例脚本先验证完整程序和十一个正确调用对照，再在临时副本中检查三十项错误。原有六项覆盖错误快照、丢失持久镜像、错误查询、非法交换及错误 Close；新增顺序负例检查漏发最后一个 Ack，以及把查询提前到持久化之前导致的效果契约不匹配；并发负例覆盖查询漏记事件、解锁时破坏表示、错误 Ack 索引、batch 条目篡改、提前关闭、跨解锁使用失效等式，以及交付漏记接收、查询越权追加写记录、在保持 LockInv 时回退历史。日志组合的新增对照确认查询可发生在各次 Ack 前，同时拒绝将查询插入同一 batch 中间，以及从组合历史中漏掉 Ack。只有真正的证明条件失败才算拒绝，语法错误和验证资源超限不算通过。

十一个正确调用对照各为 `183 verified, 0 errors`；三十项负例均被语义验证错误拒绝，无语法错误或资源超限。多写者正例覆盖复制前缀、旧条目稳定性和当前 Ack 检查；新增负例检查跳过 Ack 检查、漏发 batch Ack、记录错误 Ack、把前缀误当相等、忽略区间重叠，以及跨写者保持整个序列相等的错误主张。坏摘要由 `ImageRep` 的状态一致性要求拒绝；当前 Query 只读取条目数，不读取摘要总和。

新增五个行级并发负例分别检查：记录的值与实际 tuple 不一致、用一行的 guard 操作另一行、误认为持有行锁就冻结了全局历史、解锁时漏记更新，以及返回值与日志证书不符。

## 6. 本次可行性结论的范围

实验使用显式内存对象建模持久存储和外部网络。存储写入、镜像安装与读取按方法级原子步骤处理，只考虑成功完成的操作；一个完整镜像始终代表最新逻辑数据，没有多版本选择、撕裂写或真实 fsync 契约。崩溃可发生在已闭合边界，包括 Loading 状态，不发生在半个 batch 或复制循环内部。

观察选择完整的客户端接收序列，`deliver` 只允许在闭合边界调用。这里确实实现了这个环境纪律；不能将结论直接用于允许开放 batch 期间交付消息的并发网络。后者需要框架中的开放前缀扩展或额外边界证明。

为保持例子简洁，Append/Query 的输入直接作为调用参数，没有显式请求身份。`NextS` 通过确定性的 action 函数及其 guard 编码；本例交换和分段规则只需要回放状态，因此类型实例的前提接收该状态。真实协议需要额外历史来源时，仍须提供相应的 `I` 和规则前提。

本例支持的结论是：**文档里的两层证明、类型化规则及统一关闭组合，可以在实际代码上实现并机器检查。** batching 实例验证任意大小 batch、查询干扰、多个 batch 的连续调用及并发追加后的 join 汇总。table 实例进一步验证行级锁和一份共享日志，包括重叠的临界区及同 key 争抢。生产系统适配、跨行事务、锁外 I/O、弱内存序和活性仍需相应扩展；开放动作中途崩溃也不在当前实例范围内。
