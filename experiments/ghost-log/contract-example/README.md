# Contract framework：一个可执行、可验证的小例子

本例将 [contract framework](../../../docs/ghost-log/theory/contract-framework.md) 中的两大 obligation 落成 Verus 代码。一个追加服务先 batching，再 snapshot，最后 crash/recovery；所有操作维护同一个 `Couple` 和 `Inv`，通过同一套 `Segment/Close` 接口认证闭合区间。

这验证的是框架能否实际组织这些证明。实验没有比较直接 refinement 的证明成本，也没有把三个 pattern 同时交错执行。

## 1. 先看完整路径

[examples.rs](examples.rs) 中的 `example()` 是完整、可执行且经过验证的调用路径：

```rust
let mut server = Server::new();
server.batch_two(10, 20, 1);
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

`batch_two` 的实际顺序是 `Persist(10), Persist(20), SendReply(1,false), SendAck(1), SendAck(2)`。`persist/reply/ack` 各自都是独立函数，在开放区间上也保持 `Inv`。关闭证明将这五条效果重排、分段为 `Append(10); Append(20); Query(1)`；保留实际效果顺序，并在尾部追加 `Close` 标记。

压缩把 RAM 表示从 `(0,0,[10,20])` 变为 `(2,30,[])`，逻辑序列仍是 `[10,20]`。`install` 将压缩镜像写入模型中的持久存储。私有 buffer 中的 `30` 没有提交或产生输出，崩溃时可以丢弃。恢复从持久镜像重新建立 RAM 表示，随后交付查询回复和两个 Ack。

例子的后置条件包含完整接收序列 `[Reply(1,false), Ack(1), Ack(2)]`，以及从 spec 初态到最终回放状态的合法动作序列。观察结论不是通过让接收历史保持为空得到的。

## 2. 两大 obligation 如何落地

所有相关实现函数都要求并保持：

```text
Inv(c) = Couple(c, c.log)
       ∧ Valid(init, c.log)
       ∧ LogInv(init, c.log)
```

本例没有额外请求或存储版本身份，辅助历史谓词 `I(H)=true`。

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

[rules.rs](rules.rs) 提供两个交换实例、Append/Query/Deliver 段实例和各个停顿 label。`batch_segments` 只证明当前 batch 的重排与分段，`close_batch_two` 再将这份局部证据交给公共 `Close`，衔接已有历史。`close_batch_two` 的两个值、查询参数、旧历史前缀均为任意参数；上面的 `10/20/1` 只是一次调用。batch 长度固定为二，任意长度 batch 的关闭构造尚未实现。

## 3. 三个 pattern 各自承担什么工作

| Pattern | 实现侧的主要证明 | 关闭方式 | 复用部分 |
|---|---|---|---|
| Batching | 每次持久化、回复与确认准确记录，开放状态保持 `Couple` | 三次 typed Exchange，两个 Append 段和一个 Query 段 | 通用重排、段组合、Close 和 LogInv |
| Snapshot | 压缩循环保持 `ImageRep` | `CompactLabel` 证明完整 spec 状态保持，关闭为 Tau | 相同 Close 和 LogInv |
| Recovery | 磁盘表示始终正确，加载结果来自磁盘，恢复建立 Ready 分支 | Install/Stage/Crash/Load/Restore 各关闭为 Tau | 相同 Close 和 LogInv |

因此，实例仍需证明表示关系、真实效果以及具体规则；把这些事实组成闭合前缀的合法执行，使用的是一份公共证明。新增 snapshot/recovery 时，batch 的交换和动作段实例不需要改变。

## 4. 运行与负例

```bash
export VERUS_BIN=/path/to/verus
./verify.sh
./run.sh
python3 check_mutations.py
```

当前工作环境可设置 `VERUS_BIN=/home/users/zihao/.local/verus-shim/verus-1004`。脚本均使用 `--no-cheating`；本例没有 `assume`、`admit` 或 `external_body`。`run.sh` 在临时目录编译并运行，结束后删除产物。

使用 Verus `0.2026.10.04.fc7d32e` 的实际结果：

```text
verification results:: 76 verified, 0 errors
recovered image: base=2, sum=30, tail_len=0
received: Reply(1, false)
received: Ack(1)
received: Ack(2)
```

负例脚本先验证原始程序和三个正确的证明调用，再在临时副本中检查：错误快照摘要、崩溃清空持久镜像、查询回复取反、Ack 越过自己的 Persist、用空动作序列关闭发生了变化的状态，以及把 `Close` 当作普通事件追加、绕过关闭认证。只有真正的证明条件失败才算拒绝，语法错误和验证资源超限不算通过。

三项正确调用对照各为 `77 verified, 0 errors`；六个负例分别产生一个语义验证错误，均被拒绝。坏摘要由 `ImageRep` 的状态一致性要求拒绝；当前 Query 只读取条目数，不读取摘要总和。

## 5. 本次可行性结论的范围

实验使用显式内存对象建模持久存储和外部网络。存储写入、镜像安装与读取按方法级原子步骤处理，只考虑成功完成的操作；一个完整镜像始终代表最新逻辑数据，没有多版本选择、撕裂写或真实 fsync 契约。崩溃可发生在已闭合边界，包括 Loading 状态，不发生在半个 batch 或复制循环内部。

观察选择完整的客户端接收序列，`deliver` 只允许在闭合边界调用。这里确实实现了这个环境纪律；不能将结论直接用于允许开放 batch 期间交付消息的并发网络。后者需要框架中的开放前缀扩展或额外边界证明。

为保持例子简洁，Append/Query 的输入直接作为调用参数，没有显式请求身份。`NextS` 通过确定性的 action 函数及其 guard 编码；本例交换和分段规则只需要回放状态，因此类型实例的前提接收该状态。真实协议需要额外历史来源时，仍须提供相应的 `I` 和规则前提。

本例支持的结论是：**文档里的两层证明、类型化规则及统一关闭组合，可以在一个有实际代码的例子上实现并机器检查。** 生产系统适配、任意长度 batch，以及开放动作中途崩溃仍是后续工作。
