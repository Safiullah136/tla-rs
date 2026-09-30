# Apache Iggy VSR：主审交叉检查

日期：2026-09-30。结论：**有很强的年轻实现与真实系统信号，但当前不满足本轮严格的顺序 `&mut self`、async 仅在 host 的硬条件。** 不将旧 slate 的“young slot”结论直接沿用。

固定版本：`apache/iggy`，`3a00b5ba1ebcca9ccfaab532b406c9591a862dcb`，2026-09-29。本轮 clone 并读取 `core/consensus`、`core/shard`、`core/simulator`；未运行 Iggy 或复现新 bug。

## 采用与新功能

[官方 0.9.0 发布说明](https://iggy.apache.org/blogs/2026/09/21/release-0.9.0/)明确说明 VSR 已进入标准 `iggy-server`，不再只是未发布的分支。复杂功能包括 view change、state transfer、replica rejoin、client session recovery。因此此前“clustering 尚未发布”的描述已经过时。但新发布的功能有多少用户实际启用，尚无部署统计；不能把整个项目的用户数全部归给多副本 VSR。

## 代码形态与自研性

[`core/consensus/Cargo.toml`](https://github.com/apache/iggy/blob/3a00b5ba1ebcca9ccfaab532b406c9591a862dcb/core/consensus/Cargo.toml)依赖本地 message_bus、binary_protocol 等，没有 raft-rs/openraft 依赖。VSR 的 quorum merge、view、pipeline、client table 是自己的实现。

生产源码初步计数：`core/consensus/src` 约 **6,915 code LOC**，16 个文件；去掉注释、空行和文件尾测试区域。`dvc_merge.rs` 单独移除开头 test-only import，不能在第一个 `#[cfg(test)]` 直接截断。该数字只描述此 crate，不是完整证明闭包。

主要文件：`impls.rs` 2,387、`client_table.rs` 1,170、`observability.rs` 839、`plane_helpers.rs` 626、`dvc_merge.rs` 328 code LOC。核心源码扫描未见实际 unsafe/原子/Mutex/RwLock；但这不足以通过硬条件：

- `VsrConsensus` 的 `view`、`status`、durability markers 等使用 `Cell/RefCell`，大量协议入口是 `&self`，而非独占 `&mut self`。
- 非测试源码中有 **17 个 `async fn`**：`impls` 1、`plane_helpers` 5、`metadata_helpers` 2、`plane_mux` 9；其中包含重复 trait 实现/转发，不能当作17个独立协议动作。另有返回 `impl Future` 的 Plane 接口。
- `pipeline_prepare_common` 在 async 函数中检查 primary/status、修改 pipeline，再 await replication；`Plane` 的 request/replicate/ack 生命周期通过 Future 接口执行。
- `rollback_pipelined_prepare` 注释明确讨论：一个 append 的 await 期间，另一个 request 或 view change 可修改同一协议状态，因此恢复时要检查 view、primaryship 和 `(op, checksum)`。这不是只在外层等待 I/O 的纯顺序状态机。
- [`core/shard/src/lib.rs`](https://github.com/apache/iggy/blob/3a00b5ba1ebcca9ccfaab532b406c9591a862dcb/core/shard/src/lib.rs)还包含 async `on_message/on_request/on_replicate`，证明所需协议逻辑超出 consensus crate。未测出整个 async 闭包的准确 LOC，因此不能声称完整核心小于8K。

上述可以在 [`impls.rs`](https://github.com/apache/iggy/blob/3a00b5ba1ebcca9ccfaab532b406c9591a862dcb/core/consensus/src/impls.rs) 的 `VsrConsensus`、`rollback_pipelined_prepare`、`send_or_loopback` 以及 [`plane_helpers.rs`](https://github.com/apache/iggy/blob/3a00b5ba1ebcca9ccfaab532b406c9591a862dcb/core/consensus/src/plane_helpers.rs) 中核查。单线程 compio shard 与不存在 async 交错是两回事。

## Safety、panic 与成熟度

候选性质是已确认操作不被 view-change 丢弃、同一 log slot 不出现冲突已提交值、重试不会重复执行业务操作，以及合法输入/故障下不 panic。源码的 pipeline/loopback/status assertions 只是待证明义务，不足以确认新 bug。

已有相当完整的 [deterministic simulator](https://github.com/apache/iggy/blob/3a00b5ba1ebcca9ccfaab532b406c9591a862dcb/core/simulator/README.md)：真实 IggyShard 和协议代码，替换时钟/网络/存储，支持 fault injection、crash/restart 和不变式检查。不能描述为“测试少、没有模拟”。近期新协议和复杂恢复仍构成值得研究的信号，但不支持数值化的 bug 概率。

## 决策

按用户本轮硬条件排除完整 Iggy VSR。若未来允许验证单线程 async 交错，值得重新考虑。只抽取同步 `dvc_merge` 等辅助函数可以较容易适配，但不能把它称为完整协议案例，也不能用它替代本轮所需的协议级安全证明。
