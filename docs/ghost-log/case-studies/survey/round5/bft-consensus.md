# 第二类候选：BFT / 区块链共识

调研日期：2026-09-30。按本轮条件重新筛选，不把“尚无形式验证”作为硬门槛，也不把 0.x、unwrap 数量或没有发现测试框架当作已存在漏洞的证据。这里只负责非 Raft/Paxos 共识。

## 结论

**本组没有找到可以无条件推荐的前三名。** 最接近的是 Malachite 的同步子协议，以及 MinBFT 的完整同步研究实现；两者的限制不同。不要为了凑三个候选而把 async 共识协调层说成普通 I/O host。

| 候选 | 本轮结论 | 规模（约生产 code LOC） | 关键障碍 |
|---|---|---:|---|
| Malachite 同步 driver/state-machine/votekeeper/types | 有条件优先：只验证同步子系统 | 4,178 | 完整 core-consensus 另有 3,224 行，34 个 async fn；包含真实协议决策 |
| abcperf/minbft | 研究备用：代码形态最佳 | 5,690 | 2024-05 后无提交，实际用户弱；需确认当前学术使用；TEE/USIG 假设重要 |
| DMDcoin/hbbft | 次级备用，不标硬条件通过 | 5,680 | Arc 共享配置边界未闭合；2025-05 后无提交；不属于特别年轻实现 |
| hotstuff_rs | 排除当前原版 | 6,998 | `unsafe fn` 存在于核心 BlockTree 构造器；停更至 2024-12 |
| Hotmint | 排除完整共识核心 | 3,861 | 13 个 async fn 做决定/换 view/提交，共享 Arc<RwLock<BlockStore>> |
| hyperscale-rs | 排除完整协议，保留未来切片 | shard+beacon 21,179 | 超 8K；Arc 数据共享；尚无独立采用证据 |
| Commonware Simplex | 排除完整核心 | 未精确统计 | async actor 间分割真实共识逻辑，并非仅网络 host |
| AlephBFT | 排除完整核心 | 未精确统计 | DAG 建构、备份与可靠广播由 async 服务组合；非单一同步入口 |

前四项计数应视为初筛范围，不是证明闭包：包含类型，未包含底层密码学、序列化、持久化依赖。具体文件清单、commit 在 [bft-evidence.json](bft-evidence.json)。

## 1. Malachite：真实使用和 bug 证据最强，但完整核心不满足 async 限制

- 固定 commit `72143f6c99a98452b587e1c392bdb80944eb2232`，2026 年仍维护。
- [官方 README](https://github.com/circlefin/malachite) 声明 alpha、尚未外部审计，并说明团队转入 Circle、作为 Arc 的共识基础。官方仓库约 459 stars、159 forks（仅活跃度，不等于部署节点数）。
- 自己实现 Tendermint BFT，`Cargo.toml` 没有 raft-rs/openraft/etcd 依赖，不是这些库的包装。使用发表的 Tendermint 算法不是“etcd 移植”。
- 同步范围：`code/crates/core-{driver,state-machine,votekeeper,types}/src`。`Driver::process` 等通过独占可变状态工作，扫描未发现执行 unsafe、Atomic、Mutex/RwLock/Arc 协议字段，四库有 `forbid(unsafe_code)`；0 async fn。
- 但 `core-consensus/src/handle*` 有 34 个 async fn，包含 `on_vote`、`on_proposal`、`decide`、证书处理、恢复和高度推进。它通过 `genawaiter::sync` 实现 effect coroutine，**不等于多线程竞态**，但也**不满足用户“async 只能 host”这个字面条件**。[ADR 004](https://github.com/circlefin/malachite/blob/72143f6c99a98452b587e1c392bdb80944eb2232/docs/architecture/adr-004-coroutine-effect-system.md) 明确解释这个设计。不能偷偷把这 3.2K 行安全逻辑外包。
- 同步子系统可以验证：同一高度诚实节点不决定不同值；锁与合法投票规则；在满足认证和 validator-set 输入约束时不 panic。**不能自动获得真实系统恢复/动态成员变更安全**。

不成熟证据与反证：alpha、不断演进的同步/恢复接口支持研究；但有 Quint、模型驱动测试、Byzantine 测试，不能写成“缺乏系统性测试”。[specs](https://github.com/circlefin/malachite/tree/72143f6c99a98452b587e1c392bdb80944eb2232/specs) 是作者模型，不是实际 Rust refinement 证明。

已记录的缺陷（本轮未复现）：

1. [#1240](https://github.com/circlefin/malachite/issues/1240)：追赶时使用错误高度的 validator set 计算 proposer，导致 proposer mismatch panic。附重启落后节点的步骤。触及 engine 与 driver 的边界，是不能仅信任输入已正确的具体理由。
2. [#1206](https://github.com/circlefin/malachite/issues/1206)：应用对 proposal validity 改变判断导致 `decide` assert panic。需要确定应用合同是否允许这种变化，不自动算合法输入下缺陷。
3. [#1573](https://github.com/circlefin/malachite/issues/1573)：DecisionCommitted 与 StartHeight 到达顺序造成 debug_assert；属于 async engine，不能把它写成同步子集能排除的 bug。
4. [#1562](https://github.com/circlefin/malachite/pull/1562) 是尚未合并的 spec-only agreement harness 提案，明确不含完整归纳不变量；不能当完成证明。

搜索还返回未合并的“安全修复”PR #1592，其正文把 Rust read_exact 描述成 heap overflow/RCE，论证可疑，**没有将其算作可信漏洞证据**。

建议：如果这组的目标允许“完整而有用的同步子协议”，Malachite driver 是第一项；如果要求现成整个协议全部同步，应排除而不是改用户条件。

## 2. MinBFT：完整代码形态适合，使用和维护弱

- 仓库 [abcperf/minbft](https://github.com/abcperf/minbft)，固定 `1627918344577ceb9590425e0c39a6ff74455058`，最后提交 2024-05-29，版本 1.0.3。
- API：`MinBft::handle_client_message`、`handle_peer_message`、`handle_timeout`，独占修改自己的状态并返回 `Output`。核心无 async、unsafe、Arc/锁/原子变量命中。输入消息排序器、view-change、new-view、checkpoint、batch 由作者实现，Cargo 依赖无 raft/openraft/etcd。
- [官方文档](https://docs.rs/minbft/latest/minbft/) 给出 MinBFT 论文来源以及 ABCperf 集成。n=2t+1 的特殊阈值建立在可信 USIG 不 equivocate 之上；默认兼容 USIG 不用真正 TEE，文档明确不能在不受信环境直接使用。
- 安全目标：诚实副本交付序列前缀兼容、同一位置无冲突请求；checkpoint/view-change 不遗失已交付前缀；合法成员消息任意乱序/重复不 panic。不能把 n=2t+1 推广成无 TEE 普通 BFT。
- 有视图切换、checkpoint、USIG 计数连续化队列，适合排查实现细节。`new_view_processor.rs` 内有断言和队列访问，`usig_msg_order_enforcer.rs` 有计数递增和无上限 pending 队列，均为审计点，**没有证明可达漏洞**。`handle_peer_message` 对非法 from ID 断言，若成员身份由 host 保证则不是协议内合法输入 bug。
- 使用证据弱但非零：[crates API](https://crates.io/api/v1/crates/minbft) 本日 total 8,952，recent 132；官方 ABCperf integration 是学术使用而非独立部署。KIT 的 [ABCperf 论文](https://publikationen.bibliothek.kit.edu/1000164946/151753750) 给出研究来源；搜索到 2026 学位论文使用 MinBFT，但本轮未核实其确实使用这个固定 Rust commit，所以**不把它算“仍被实际使用”的已确认事实**。
- 测试不能称少：仓库有大量 inline 参数化测试、正常流程、多节点与 view-change 测试；简单 `#[test]` 数量会漏 rstest。未发现 TLA/Quint/Jepsen 不等于不存在。

建议：若能确认 ABCperf 目前确有使用，可作为小规模研究 case；按 OSDI 真实系统影响力它弱于 Malachite。不能仅为了更可能有 bug 选一个长期无人维护的研究仓库。

## 3. HBBFT / DMD 分支：架构接近，但不是年轻优先项

- 原始 [poanetwork/hbbft](https://github.com/poanetwork/hbbft) HEAD `d52be00d0e3a1e2872c8d42a076e0dc3cb86b175`，2020-03-20。GitHub pushed_at 更晚不能代替主分支最后代码日期。
- [DMDcoin/hbbft](https://github.com/DMDcoin/hbbft) 固定 `4edcd5cf5f370e6862d6d84d7ae4f05c0eb88074`，2025-05-26。作者算法库分支，不是 Raft wrapper。核心为 `handle_message`/`handle_input` 返回 Step，async 协议不使用 Rust async fn。
- 顺序核心约 5,680 行，但 `Arc<NetworkInfo>`/`Arc<ValidatorSet>` 很普遍。本轮没有证明这些对象不跨线程共享；按用户严格条件不给直接 ✓。
- 原项目有专业审计、proptest、simulation、专门 hbbft_testing，老而不是测试稀薄的新实现。DMD 组织有使用 HBBFT 的链客户端和工具，但本轮没有核实当前生产版本对这个 commit 的确切引用。
- 抽象安全目标是 BFT atomic broadcast 的 agreement、integrity、total order；动态成员和密钥生成是高风险边界。这里“asynchronous BFT”是网络故障模型，不能因名字把它误判成 Rust async。

## 4. 其他排除项

**HotStuff-rs**：[源码](https://github.com/parallelchain-io/hotstuff_rs/blob/f1ce8ffea72a0d3c93c5f2627ecf404021d1a9e8/src/block_tree/accessors/internal.rs#L96) 有真实 `pub unsafe fn new_unsafe`，不是注释关键词。整体约 7K，0 async fn，Cargo 自研；但硬条件不满足，不应以“unsafe 可能无必要”当成原版合格。版本 0.4.x，近期下载 427、总 16,989；最近代码 2024-12。它的动态 validator set 有价值，但不是本轮立即选项。

**Hotmint**：固定 `3786fd2e52389cf74d77cdc66e0ffcab3078dbf6`，2026-09 活跃，0.8.13；crates recent 292、total 921。自研 HotStuff-2，NBnet 链是同组织下游，不能升级成外部部署。[audit.md](https://github.com/NBnet/hotmint/blob/3786fd2e52389cf74d77cdc66e0ffcab3078dbf6/docs/audit.md) 明确 `project has never been deployed`；报告由 `/x-review` `/x-fix` 管理，列出 unsigned QC、commit ancestry、overflow 等修复，只算作者自报而非独立审计。完整共识 `engine.rs` 的 10 个 async 方法做收消息、形成 QC、提交和换 view，另有 3 个 sync.rs async；`SharedStoreAdapter(Arc<RwLock<Box<dyn BlockStore>>>)` 是真实共享状态。不能只抽 state.rs 就称验证完整共识。

**Hyperscale-rs**：固定 `af1f856b9c3f7035d60f4a787d97cc4d2d67e8f7`，2026-09 活跃、30 stars/14 forks。README 宣称 entire protocol sans-IO，与代码 0 async fn 一致；有明确 atomic cross-shard commit 与 BFT agreement 目标，有真实 production runner 与 deterministic simulator、Quint/Apalache。不因有 DST 排除，而是 shard+beacon 已超 21K（未加 cross-shard execution、types）。Arc 共享 transaction/topology/certificate 对象很多，也需严格审计跨线程边界。README 明确 WIP/do not use，未核实独立用户；不能把另一种 Radix Hyperscale 的 500K TPS 公共测试归给这个 Rust 重写。

**Commonware Simplex / AlephBFT**：真实项目、有用户，但完整协议被 async actor/services 组合；Commonware voter/batcher/resolver 的 async 执行含协议状态迁移，Aleph 的 DAG 创建/备份/可靠广播同样如此。只证明一个同步 helper 不能满足完整 agreement 目标。未继续精确计数。

## 方法与限制

本轮完成：克隆 9 个仓库；读取关键 Cargo、入口、状态类型、README、测试和少量问题；没有运行协议测试，没有复现漏洞，没有做代码证明。无依赖 raft/openraft/etcd 只是 wrapper 排查的一个必要证据，同时读了状态迁移代码，不把 Cargo 的缺项当作足够证明原创。

计数用 cloc 1.98，对源目录剔除名为 tests/testing 的目录，并在顶层 `#[cfg(test)] mod ... {` 前截取。因此只是约数；不会因文件开头 `mod tests;` 错误裁掉后续生产代码，但文件中测试模块后再出现生产代码会低估，零散 cfg(test) 帮助函数会高估。保留具体清单便于 pilot 用语法树重新统计。跨文件测试数量不等于覆盖率，报告没有据此认定测试不足。

对所有候选的 panic freedom 都应明确：允许的配置、成员身份、认证失败、重复/乱序、数值边界以及资源上限。不能把“违反前置条件的调用导致 panic”自动当 bug，也不能为证通而假设 peer 永远给出良性内容。
