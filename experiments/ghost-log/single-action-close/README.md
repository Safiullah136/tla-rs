# Ticket 管理的单 action Close

本实验用 ghost ticket 连接跨函数产生的 effects：发生实际状态变化或输出时，追加原始日志，并在 ticket 账本中登记对应位置；关闭时，从账本取得该操作的 effects，证明它们实现一个 action。原始日志保持 append-only，其他操作尚未关闭的 effects 继续保留。

这是对当前 paper 关闭接口的扩展。paper 用 `last_boundary` 定位连续区间，允许一个区间解释为多个 actions；共享 `ghost_log_core` 则将一个连续区间解释为一个 action。本实验每次只关闭一个 action，但其 effects 可以与其他 action 的 effects 交错，不再用最后一个 raw Close 定义下一 action 的起点。

## Ticket 怎样跨函数连接 effects

`Ticket` 是当前日志内的 ghost `nat` 标识。`Book.begin()` 使用递增的 `next` 分配新标识；它不是跨日志的全局 ID，也不是不可复制的线性资源。服务调用 `tickets::append(H, book, t, event)` 时，接口自动用当前日志长度生成位置，同时追加原始记录并登记归属。`tickets::close(H, book, t, action)` 自动取得该 ticket 的全部位置，追加 Close 并将 ticket 标记为已关闭。调用者无需给这两个接口传位置。

服务使用两份 ghost 映射连接实际操作与 tickets：

- `pending_appends[k]` 保存第 `k` 条 entry 的 ticket。`append_entry` 完成实际 `Vec` 更新后，记录 `Set`，登记其位置，并建立这个映射。`flush_two` 调用两次 `append_entry`。
- `ack(k)` 用其已有的业务参数 `k` 查询映射。实际 output 队列加入 `Ack(k)` 后，日志追加 `Send`，新位置登记到同一个 ticket。记录数据时不会提前记录 Ack。
- `query(r)` 实际计算并入队回复，记录 `Send`，为其创建 ticket。它返回 `(bool, Ghost<Ticket>)`，并在 `pending_queries` 中保存 `QueryInfo { request: r, at_len }`，以便稍后关闭。

服务的关闭接口是 `close_append(k)` 和 `close_query(ticket)`。它们从账本自动取得全部 `ids`；Append label 来自该 entry 的值，Query label 来自保存的请求参数。调用者不能通过这两个接口传入任意 record indices 或另一个 action label。

底层 raw `Close` 仍保存 `action + selected indices`，其格式不变。ticket 及两个关联映射是独立的 ghost 账本，不给普通 raw effects 增加 tag，也不改变它们的记录顺序。

## 被检验的交错执行

两个值 `x`、`y` 可以是任意 `u64`：

```text
flush_two(x, y)        // 两条 Set，各登记到自己的 ticket
ack(1)                // Send(Ack(1))，登记到第一个 ticket
close_append(1)       // 只认证 Append(x)
(ok, ticket_q) = query(1)  // Send(Reply(false))，保存查询 ticket
ack(2)                // Send(Ack(2))，登记到第二个 ticket
close_append(2)       // 只认证 Append(y)
close_query(ticket_q) // 只认证 Query(1)
```

第一条 Close 之后，真实 entries 和 raw replay 都是 `[x,y]`；已认证 action 的状态则是 `[x]`。第二条 `Set` 仍属于一个 open ticket，执行这些 pending effects 才能从已认证状态重建完整状态。关闭第一个 action 不需要回退真实状态或改写旧日志。

这个例子展示可执行代码中两个 Append 的状态更新与 Ack 交错，以及延迟关闭 Query。它使用固定调用顺序，没有多线程、锁或调度器证明。

[ticket_examples.rs](ticket_examples.rs) 另行检查消息内容相同的情况：空服务连续执行任意参数的 `query(r0)` 和 `query(r1)`，两次回复都是 `Reply(true)`，但返回不同 tickets，并分别保存请求参数。先关闭第二个 ticket，再关闭第一个，认证路径为 `Query(r1); Query(r0)`，两个原始 Send 都被消费一次。归属来自各自的 ticket，不依赖消息内容能否区分。

## 步骤不变式与关闭证明

每个服务步骤保持三项框架义务：

- `Couple`：实际 entries 等于原始日志的状态 replay。只有 `Set` 改变这份 replay。
- `IOMatch`：实际 output 队列等于原始日志的 `Send` 投影，精确保留顺序和重复次数。
- `LogRefines`：每条 Close 在追加时都满足单 action 的 `close_ok`。

此外，`Server::inv` 保持两项辅助不变式，不能只靠三项框架义务推断 ticket 正确：

- `Book.wf` 要求每个 raw effect occurrence 恰好属于一个 ticket，open tickets 的记录恰好仍未认证，已经关闭的记录不能再次消费。
- `routing` 绑定 ticket 的业务含义。Append ticket 的记录必须是该 entry 的完整前缀快照，加上可选的一条 `Ack(k)`；Query ticket 必须对应保存的请求参数、当时的 entries 长度和实际回复。两种映射互不重叠，覆盖所有 open tickets。

因此，把一个合法 record 登记到错误 ticket，并不只是账本问题：它必须通过服务的归属不变式。当前 Ack 接口也要求该 ticket 尚未记录 Ack，防止重复确认。

**Ticket 解决归属，不自动证明 action 合法。** 具体关闭证明仍须建立 `can_close_append` 或 `can_close_query`，它们使用账本中的 ids 检查 `close_ok`：

1. 所选位置非空、不重复，且都仍未认证。
2. 从此前已认证 actions 的终态出发，原 pending 顺序与“该 ticket 的 group + 剩余 pending”均满足 effect 的执行条件，且结果相同。
3. 该 group 恰好实现标注的一个合法 action，具有相应的消息集合。

`scenario.rs` 提供这个交错执行的具体证据。`soundness.rs` 证明任意历史中的剩余 effects 不会被丢弃、已消费位置不能复活，以及 pending 清空时已认证 actions 构成合法执行。这些是当前 toy 语义上的定理，不是自动处理任意协议的分解算法，也没有构造逐次相邻交换的通用 exchange plan。

## 证明范围

这是保留显式关联的模式：entry index 或返回的 ghost ticket 把后续操作接回已有工作。它没有实现从任意无关联 event pool 中按等价关系寻找匹配 effects 的机制。另一个实现需要证明自己的关联方式和关闭条件。

raw `IOMatch` 使用精确消息序列，但关闭侧的协议模型使用**发送消息集合**。真实发送顺序是 `Ack(1), Reply(false), Ack(2)`；认证顺序是 `Append(x), Append(y), Query(1)`。完整认证定理比较 entries 和消息集合，不证明发送顺序、FIFO 网络或客户端接收 trace 的 refinement。集合本身也忽略同值消息的重复次数；服务的单次 Ack/Reply 约束并不将这个定理自动加强为序列或 multiset 等价。

证明重排使用的内部 `State` 包含 entries 和发送集合；paper 风格的状态 `replay` 仍只返回 entries，通信由单独查询提取。存在 pending effects 时，已认证前缀只解释已关闭部分；不能把它直接当作完整可观察执行的 refinement。

数据与 output 都使用真实 `Vec`，但这里只将数据更新作为持久化操作的模型，不验证磁盘、`fsync`、崩溃恢复、网络发送或消息接收。对应关系在代码步骤边界保持。

## 文件与验证

- [lib.rs](lib.rs)：原始记录、状态 replay、通信查询和单 action Close 条件。
- [tickets.rs](tickets.rs)：ticket 分配、记录归属、关闭及账本不变式。
- [routing.rs](routing.rs)：entry/query 与 ticket 的语义关联，以及日志增长时的保持引理。
- [implementation.rs](implementation.rs)：实际数据/队列操作、跨函数 ticket 映射和关闭接口。
- [scenario.rs](scenario.rs)：任意两个 `u64` 值的交错执行与三次关闭证明。
- [ticket_examples.rs](ticket_examples.rs)：同值消息对应不同 tickets，并按相反顺序关闭的正例。
- [soundness.rs](soundness.rs)：原始日志、已认证 actions 和剩余 effects 的关系。
- [negative.rs](negative.rs)：九个拒绝结论，覆盖缺少 Ack、重复消费、未来位置、依赖顺序、关闭后继续登记、漏登记、错误 Ack 归属及跨 ticket 重复归属。

运行全模块验证：

```bash
VERUS_BIN=/home/users/zihao/.local/verus-shim/verus-1004 \
  experiments/ghost-log/single-action-close/verify.sh
```

2026-10-25 使用上述命令完成全模块验证，未使用局部模块或函数过滤：

```text
verification results:: 68 verified, 0 errors
```

验证启用 `--no-cheating`；源码没有 `assume`、`admit` 或 `external_body`。证明仍以 Verus 与其标准库为基础。
