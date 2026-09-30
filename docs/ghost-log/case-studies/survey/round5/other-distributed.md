# Round 5：年轻的非共识分布式协议

调研日期：2026-09-30。范围：自研 Rust 的广播、成员管理、带 epoch 的控制协议、2PC、租约。沿用用户本轮标准，不把“大规模部署”“没有既有模型”当作硬条件；也不把 0.x、`unwrap` 数量或少量测试直接解释为高 bug 概率。

## 结论和排序

**本组没有发现一个同时满足全部硬条件、明显不成熟、且有充分实际使用证据的无保留推荐。** 下列三个值得保留，但不能把条件藏起来：

| 顺位 | 候选 | 分类 | 判断 |
|---|---|---|---|
| 1 | **iroh-gossip** | **有条件子集** | 用户与近期实际缺陷证据最强；纯协议只有约 1.85K code LOC。但默认 metrics 会进入共享计数器，需选关闭 metrics 的构建；性质是广播完整性、跨 topic 隔离、成员/广播状态协调，不是共识或永久 exactly-once。 |
| 2 | **foca** | **核心硬条件合格，筛选条件偏弱** | 最干净的顺序核心，约 2.27K code LOC，自带明确 no-panic 承诺、有 Corrosion 等实际使用。但已 2.0、维护约五年、测试充分，不适合包装成“年轻高风险”实现；安全目标比 agreement 弱。 |
| 3 | **webrtc-rs/signaling** | **有条件子集，使用门槛待确认** | 新的 room/SFU 协调协议，约 3.20K code LOC，epoch、加入屏障、worker 重连重放适合找错。authority 核心合格；完整两端协议仍有 async/atomic。仅 221 次下载、一个直接下游 AppRTC，不能确认独立真实用户。 |

如果用户要求“必须明显不成熟，而且必须证明完整分布式协议”，本组目前应回答 **尚无严格通过者**，不应为了凑三个案例把上述候选升格。Trust Quorum 仍可作为工业补充，但已有模型检查、完整 crash 安全依赖 host 持久化顺序，也不是本轮最好的“高出错概率”目标。

## 证据口径

- 已 shallow clone、检查固定 commit 的 manifest 和关键处理函数。三项主要候选均未依赖 `raft-rs`、`openraft`、etcd；协议源码确实自行实现。**manifest 无依赖只是排除 wrapper 的第一步，不构成原创性证明。**
- code LOC 用 `cloc` 排除注释和空行，并在人工确认的文件尾部 `#[cfg(test)] mod test/tests { ... }` 前截断；不在任意 `#[cfg(test)]` 处截断。单独的 simulator/testing 文件排除。文件级数字见 [source-counts.json](other-evidence/source-counts.json)，脚本见 [count.py](other-evidence/count.py)。脚本以本轮 `/tmp/ghost-round5-other` clone 为输入，目录搬迁时需调整 base。
- 计数是明确的候选源码范围，不是完整证明依赖闭包；容器、codec、随机数、时钟等依赖仍需合同。这里“无 unsafe/原子”指作者的协议核心及其直接持有的共享协议状态，**没有审计所有依赖的内部实现**。若要求连 `bytes`、标准库容器的底层 unsafe 都不存在，这些候选尚未满足该更强要求。
- 下载是 crates.io API 截止本日累计值/recent_downloads 原字段，不代表用户数。固定 commit、日期、反向依赖结果见 [repositories.json](other-evidence/repositories.json)。
- 本轮运行了 signaling 38 个库测试、foca 默认特性 79 个库测试，均通过。没有完成新 bug 的协议级复现、模型检查或形式化证明。

## 1. iroh-gossip：最值得做短期缺陷探索，但要先收紧边界

固定版本：[`2885dd9f1120e46aca5acbcd7f212e4c64e278b9`](https://github.com/n0-computer/iroh-gossip/tree/2885dd9f1120e46aca5acbcd7f212e4c64e278b9)，2026-09-29，crate 0.101.0。

### 代码与 async 边界

`src/proto.rs` 和 `src/proto/{state,topic,hyparview,plumtree,util}.rs` 共 **1,847 code LOC / 2,768 物理行**。`State::handle(&mut self, event, now, metrics)` 一次处理输入并返回输出；HyParView 管成员，PlumTree 管广播树。六个文件中无直接 `unsafe`、async、锁或显式 Atomic 类型。[入口](https://github.com/n0-computer/iroh-gossip/blob/2885dd9f1120e46aca5acbcd7f212e4c64e278b9/src/proto/state.rs#L233)

但不能只 grep 这六个文件就打勾：入口接收 `Option<&Metrics>`，会调用 `Counter::inc`，默认 feature 包含 `metrics`，网络 host 总是传 `Some(&self.metrics)`。**严格候选配置应为关闭 metrics 的构建，并审计关闭后 counter 确实为空操作；或者 host 传 None。** 已确认下游 iroh-docs 本来就使用 `default-features=false, features=["net"]`，这是已有配置而非凭空裁剪。

协议六文件 **0 个 async 函数、0 行 async 协议转移**；但完整产品绝非“async 只有收发字节”：`net.rs` 管连接状态、拨号队列、topic 订阅生命周期、断开事件映射、背压，`handle_in_event_inner` 约 80–100 物理行把协议输出转为真实效果。`api.rs`、`net/util.rs` 还有接入和 framing。若性质涉及“用户成功发送一定可靠交付”“取消订阅绝不提前断开”，这些 host 逻辑必须纳入，不能直接假设正确。[host 输出处理](https://github.com/n0-computer/iroh-gossip/blob/2885dd9f1120e46aca5acbcd7f212e4c64e278b9/src/net.rs#L668)

### 安全目标

可选择的有限坏前缀性质：

1. 非 Byzantine、hash 无碰撞、正确 transport 身份映射条件下，交付的 `(topic, payload)` 来自该 topic 的合法广播，内容不被转发过程更改。
2. 处理过 `NeighborDown` 后，旧控制消息不能把 peer 无授权重新加入 eager/lazy 广播集合；需明确允许的 transient 状态和输入顺序。
3. 对 **Swarm** 消息，在消息 ID 保留窗口内不重复交付；**不能**声称永久去重，亦不能把只对邻居广播的语义偷换为全网广播。
4. 合法配置、合法输入和时钟合同下无 panic；无效但可解码网络输入按明确威胁模型处理。

这是分布式广播协议，来源是独立 HyParView/PlumTree 论文，但“所有节点最终收到”是 liveness；它不提供原子广播、全序广播、线性一致性或持久确认语义。[协议文档及论文链接](https://github.com/n0-computer/iroh-gossip/blob/2885dd9f1120e46aca5acbcd7f212e4c64e278b9/src/proto.rs)

### 成熟度、用户和 bug 证据

- 746,081 累计下载、372,930 recent_downloads、36 个 crates.io 反向依赖记录。已经检查当前 [iroh-docs manifest](https://github.com/n0-computer/iroh-docs/blob/main/Cargo.toml) 和 [p2panda-net manifest](https://github.com/p2panda/p2panda/blob/main/p2panda-net/Cargo.toml)，均直接依赖 0.101.0。不能把整个 Iroh 的采用规模全部归给 gossip。
- crate 仍 0.x、2026 年有多起 churn/cache/连接生命周期问题，但代码历史早于独立仓库 2024 年建立，不能称刚写成的新实现。
- 已有 seed 驱动确定性网络模拟、批量广播测试、故障场景，并非“没有 DST”。本轮范围内 10 个 test 属性、525 物理行尾部单测，**不含** `src/proto/sim.rs`、`tests/sim.rs` 和 net 集成测试；因此不能凭这个数字宣称测试少。
- [#127](https://github.com/n0-computer/iroh-gossip/issues/127)、[修复 #128](https://github.com/n0-computer/iroh-gossip/pull/128)：消息 ID 缓存从未清理，内存持续增长。属于真实核心缺陷，但 OOM 不自动等于消息完整性违反。
- 当前开放 [#161](https://github.com/n0-computer/iroh-gossip/pull/161)：多个 map 未清理，以及某 topic 提前关闭仍被另一 topic 使用的连接；作者附回归测试。**尚未合并不等于本轮已复现。**
- 当前开放 [#163](https://github.com/n0-computer/iroh-gossip/pull/163)：旧邻居的 Graft/Prune/IHave/payload 可把已被成员层删除的 peer 加回广播集合；同时有 isolated peer 恢复、simulation 模型差异等问题。前者对应可尝试证明的跨层 invariant，后几项主要是 liveness/performance，不能混在一起写 safety bug 故事。
- [#140](https://github.com/n0-computer/iroh-gossip/issues/140) 的 JoinError panic 属于 async host，不应归功于只验证 proto 的工作。

**新静态线索，未确认 bug：** `plumtree::Round(u16)::next` 直接 `self.0 + 1`，`on_gossip` 对解码得到的 round 继续加一。debug/开启 overflow-checks 的构建存在溢出检查义务；release 默认则可能 wrap。需检验合法网络行为能否达到上界、网络字段是否被过滤，以及用户所需 no-panic 是否包括恶意但可解码输入。不能仅凭这行认定新协议 bug。[源码](https://github.com/n0-computer/iroh-gossip/blob/2885dd9f1120e46aca5acbcd7f212e4c64e278b9/src/proto/plumtree.rs#L137)

**建议：** 短 pilot 先处理 metrics 配置、复现 #163 的 eager/lazy membership invariant，再查 panic 输入域。若只剩恢复速度与资源泄漏，它不是最强的分布式 safety 主案例。

## 2. foca：最干净的硬条件案例，但“年轻”不成立

固定版本：[`9b9963a28edbd412363b677d9958fe5846b82482`](https://github.com/caio/foca/tree/9b9963a28edbd412363b677d9958fe5846b82482)，2026-08-02，**2.0.0**。GitHub 是作者主仓库镜像。

### 代码与性质

11 个生产源文件（包括可选 Postcard codec，不包括 `testing.rs`）共 **2,274 code LOC**。核心 `Foca::handle_data`、`handle_timer`、`apply_many` 都经 `&mut self` 修改成员状态，输出通过同步 `Runtime` trait 回调。`#![forbid(unsafe_code)]`、`no_std`，生产核心 **0 async、0 显式 Atomic/Mutex/RwLock/Arc**。Tokio 只在 dev-dependencies 和可选示例驱动，不承担库内协议决策。[manifest](https://github.com/caio/foca/blob/9b9963a28edbd412363b677d9958fe5846b82482/Cargo.toml)、[核心](https://github.com/caio/foca/blob/9b9963a28edbd412363b677d9958fe5846b82482/src/lib.rs)

是作者自行实现 SWIM 及 suspicion/感染式传播扩展；README 说明作者先自行实现再比较 memberlist，不能把它误判为 etcd/raft wrapper。

**可证明的 safety 应当是：** 同一个成员地址不会同时暴露两个活跃身份；已知过时身份不能覆盖较新身份；在未忘记该 incarnation 的条件下，stale Alive 不能复活 Down；旧定时器不能把新 probe/新 incarnation 标成失败；输出 membership notification 与内部状态一致。需要给 `Identity::win_addr_conflict` 的顺序性质、codec、runtime 合同。

这些不是“永不误判存活”“所有节点始终看到相同成员集合”——SWIM 不保证后两者。自定义 broadcast 也不是全序/可靠一致广播，不能取这种强目标给它判错。

**no-panic 是作者明确承诺**：除分配失败 abort，只有用户提供的 Codec/Runtime/BroadcastHandler 可能导致崩溃。因此这个目标不是研究者强加；要在合理配置、身份及回调合同下覆盖所有 handle 序列。[crate 文档开头](https://github.com/caio/foca/blob/9b9963a28edbd412363b677d9958fe5846b82482/src/lib.rs#L36)

### 使用、成熟度和 bug

- 226,880 累计下载、63,061 recent_downloads，8 个反向依赖。最明确是 Fly.io 的 [Corrosion](https://github.com/superfly/corrosion)，官方 README 明确使用 Foca 管成员；**当前 Corrosion manifest 依赖 0.19.0，不是本轮 2.0.0**，集成评测要选择对应版本或实际移植，不能声称 2.0 已部署于 Fly.io。
- 2021 年起维护，2025-12 升 1.0，2026-08 升 2.0。最近版本主要是依赖/API 调整，没有证据显示近期新上复杂协议功能。2024 年 0.17 才是较大的地址/身份冲突改造。
- 统计范围尾部单测 3,476 物理行、78 个 test 属性；本轮默认特性实际运行 **79 个测试全部通过**（包括额外 testing 模块，且与 optional codec 特性选择不同）。这是测试投入较充分的项目。未在审阅源码/CI 中发现模型检查、Jepsen 或完整网络 DST；仅表示本轮未发现。
- [CHANGELOG](https://github.com/caio/foca/blob/9b9963a28edbd412363b677d9958fe5846b82482/CHANGELOG.md) 0.17.1 明确修复 stale identity 消息未丢弃，适合历史安全回归。
- [#40](https://github.com/caio/foca/issues/40) 是用户报告三节点重启时 debug assertion panic；评论确认用户版本 **0.17.2**，作者说 0.19 前已知，并认为 release 中只是额外分配。不能把它写成当前 2.0 的新 bug 或 release 数据损坏。
- [#26](https://github.com/caio/foca/issues/26) 有 Corrosion 日志和 probe 周期问题；应进一步区分 host timer 合同与核心问题。

**建议：** 作为快速建立“作者承诺不 panic + 身份/定时器 safety”的验证案例很合适；作为“我们专门找年轻实现，预期很容易发现新 bug”的首选不合适。若篇幅只允许一个非共识案例，应先衡量这种较弱安全目标是否足以支撑论文故事。

## 3. signaling：新且复杂，但尚不够格无条件推荐

固定版本：[`cb04eac27b5cbf6fbe92b26de0915bcb6fed2f11`](https://github.com/webrtc-rs/signaling/tree/cb04eac27b5cbf6fbe92b26de0915bcb6fed2f11)，2026-09-04，0.5.0。实际下游 AppRTC：[`f2ddece385e7e3944dd6ddf7d5017a7f9dc5a4e9`](https://github.com/webrtc-rs/apprtc/tree/f2ddece385e7e3944dd6ddf7d5017a7f9dc5a4e9)。

不是媒体 parser，而是 **signaling authority、远程 SFU worker 和浏览器之间的分布式房间控制协议**。两人 P2P；第三人加入时 authority 选择 worker，逐个发送 JoinMember，全部确认后才发布 SFU mode；回落 P2P 时更新 signal epoch，旧消息应被 fencing；worker 断开重连后同步 room 投影、重放未确认命令。[作者协议说明](https://github.com/webrtc-rs/signaling/blob/cb04eac27b5cbf6fbe92b26de0915bcb6fed2f11/README.md)

### 代码与 async 边界

`src/*.rs` 8 文件共 **3,204 code LOC**，其中 `v2.rs` 1,629、`collider.rs` 806；生产 3,697 物理行，测试尾部 1,579 物理行/38 测试。本轮 **38 个库测试全通过**。authoritative `RoomTable` 与 `Collider` 直接 `&mut self`，源码 **0 unsafe、0 async、0 Atomic/Arc/锁**。manifest 仅 sansio、uuid、base64、serde/json、log，无共识封装依赖。

`apprtc/src/signaling_server.rs::run` 约 60 物理行 async event loop 独占 Collider，以 channel 收取输入，然后同步调用 handler、排出输出。此处房间准入、epoch、commit barrier 决策确实都在同步库内；但连接 ID、消息正确路由、输出失败处理仍是合同。

**端到端证明有实质缺口：** worker 端的 `apprtc/src/sfu_server.rs::run_session` 约 90 物理行 async 函数保存/重放 pending events、接受 EventAck、分发命令；该文件通过 `Arc<AtomicU64>` 分配事件 ID，并有并行 media workers。另有约 200 物理行同步 `apply_command`/`sync_room` 维护 worker 的生命周期/assignment epoch 投影。它们不是可全部忽略的 I/O。

因此只验证 authority 可以说“**从合法 worker ack 到 commit 的安全**”；不能说已证明整个分布式 handoff、replay、fencing，除非把 worker 合同落到实际代码。完整实现原样不满足本轮单线程/无原子硬条件。[worker 代码](https://github.com/webrtc-rs/apprtc/blob/f2ddece385e7e3944dd6ddf7d5017a7f9dc5a4e9/src/sfu_server.rs)

### 可定义的目标和风险信号

- commit SFU 模式前，每个参与成员都有匹配 room/client/lifecycle/assignment epoch 的 worker 成功确认。
- retired signal epoch 的浏览器消息不产生转发；旧 worker connection 的回包不能影响当前会话。
- 未匹配 request 的结果不完成另一条命令；失败/回滚/重连不能把已取消准入回复成成功。
- 合法输入序列下 no-panic，尤其退出和过渡中的 late ack；避免假设 `expect("room checked")` 所依赖的跨步状态恰好存在。

需明确不保证持久存储确认、不保证透明 worker migration，也不保证全部媒体帧安全。AppRTC 官方 README 明确后续 SFU 加入未重新检查 capacity，属于已声明限制，**不能把超容量自动当新 bug**。

**年轻证据强、使用证据弱：** 仓库 2026-07 建立，七月从 AppRTC 拆出，V2/SFU 功能新；crate 0.5.0，仅 221 累计下载、200 recent_downloads，一个直接反向依赖 `apprtc`。AppRTC 是官方可运行参考应用，并给出 appr.tc 首页，但本轮未证明该服务运行这个具体 Rust 版本，也未确认独立下游/实际用户。现有测试不为零；未找到模型检查/Jepsen/DST，不能从“新仓库”反推之前没有测试。

**静态审计线索，未复现：** `next_lifecycle`/`next_command_id` 使用 saturating_add，达到 u64 上界后重复 ID；应明确“任意规模”定理是否处理标识符耗尽，不能只将其抽象成无限递增自然数。更实际的检查点是 `handle_command_result` 先按 request_id 移除 pending，再验证 worker/返回内容，检查错误来源是否能破坏其他 room 的过渡。后者需要合法 worker、全局 ID 唯一性和连接合同，不能直接称漏洞。

**建议：** 只有在确认用户接受 authority 子系统、且找到非示例使用之后才上升为正式案例。它是值得保留的“新协议探索线索”，目前不是比 foca/iroh 更稳妥的选择。

## 其他候选：为什么没有晋级

| 项目/固定 commit | 审查结果 | 原因 |
|---|---|---|
| [chitchat `12b30ded`](https://github.com/quickwit-oss/chitchat/tree/12b30deda0a1e447d21cd425f3dfa9cbd2b616fd) | **硬条件排除，原样** | 自研 Scuttlebutt，有 Quickwit 和 239,609 下载；但 NodeState 持有 `Listeners`，内含 `Arc<RwLock<...>>`、AtomicUsize。`set`/delta 应用触发监听器，不能称纯 host。服务端还有 `Arc<Mutex<Chitchat>>`；async `gossip_multiple` 参与选 peer/维护状态。顶层生产源码约 3,168 code LOC（含 server，不含 transport），规模不是问题。 |
| [PgDog `57cf9d4c`](https://github.com/pgdogdev/pgdog/tree/57cf9d4caddb7c03e007382cad77aa06669e1220) | **硬条件排除** | 自研 2PC，真正有安全目标；但 phase_one/phase_two/done 均 async，Manager 持有 Arc<Mutex>、AtomicBool、ArcSwap，recovery/WAL/checkpoint 共同参与决策，不能把 async 全推给 host。 |
| [dlock `f6f9c60f`](https://github.com/kodebooth/dlock/tree/f6f9c60ff516786f1b0b649740fe00fc5e109d2a) | **硬条件和使用门槛均不满足** | DynamoDB conditional write 租约/fencing；acquire/retry/renew/release 本身 async、以 &self 工作，不是顺序 &mut FSM。89 累计下载、15 recent、0 反向依赖，未确认真实用户。 |
| [Commonware `4a758949`](https://github.com/commonwarexyz/monorepo/tree/4a7589497bf0efe697ddec479badb8d068e124db) 的 buffered broadcast | **原样排除** | author-owned，但 engine async run 结合 channel 回应、共享 Arc 消息；已有大量 deterministic runtime 网络测试，不符合本轮偏好。不能把旧文档中的 ordered_broadcast 路径当当前布局；本轮实际审计 broadcast/src/buffered。共识组件由另一组评估。 |
| [Trust Quorum](https://github.com/oxidecomputer/omicron/tree/888be08e840aa54155ac4e217e519d467834fb1a/trust-quorum) | **工业备选，不作本轮 top 3** | protocol crate 是真实 sans-I/O 自研状态机，约 4.2K 物理行（沿用前轮口径，非本表 code LOC）；产品新协议仍在维护、有真实使用，但已有 TLA 模型检查、property tests，不宜以“少测试”宣传。async task 的 save-before-response/notification、Nexus 事务协调是 crash safety 必要条件；本轮只复核 manifest、无显式同步原语扫描和 commit→save 顺序，没有重做全闭包审计。 |
| [octopii](https://github.com/octopii-rs/octopii) | **wrapper 排除** | 官方用法显式启用 openraft；不能将其主复制协议算自研。本轮未 clone 深审自称 WAL 的“2PC”，且本地双日志提交不自动是分布式原子提交。 |
| [redlease](https://github.com/nijatsdev/redlease) | **语言不符** | 检索命中 fencing，但 clone 后不是 Rust 项目，不继续。 |

本轮没有把 HTTP parser、单机 WAL、SQL lock wrapper、CRDT convergence 本身当成满足本组条件的分布式 safety 案例。仅从 grep 中看到 panic/unwrap、开放 PR 标题或作者 README 自称“可靠”，都不足以宣布找到了新 bug。

## 实验决策

1. 若目标是本轮最有希望快速接触真实缺陷：先做 **iroh-gossip 的 metrics-disabled 协议核心**，以近期 #163 的明确状态 invariant 和 no-panic 为切入；把既有 DST 算作优势而不是隐藏它。
2. 若目标是最小移植风险、作者承诺清楚：做 **foca**，但接受它较成熟、协议 safety 相对局部这一事实。
3. 若要刻意寻找刚加入复杂功能的协议：**signaling 留在待确认池**，先解决使用门槛和 worker 边界，不能先投入完整证明再发现 scope 不符合用户要求。

若共识组找到同样纯核心、真实采用、近期成员变更/恢复复杂度更高的候选，应优先于本组的勉强匹配。
