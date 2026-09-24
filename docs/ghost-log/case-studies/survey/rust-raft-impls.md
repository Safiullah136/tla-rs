# 不成熟的 Rust Raft 实现：找 bug 用的 case study 候选（2026-09-24）

**目的：证明 refinement 能在真实代码里找到 bug。** raft-rs 的主干照 etcd 翻译，协议层很难再找到
refinement 能抓的 bug（我们唯一一条 refinement 独有的发现，第 4 条，也出在 TiKV 自己加的两个优化之间）。
找 bug 的概率取决于"代码有多少地方是作者自己在做协议决策"，所以这里专找**协议逻辑由作者自己写、
还不成熟**的 Rust Raft 实现。

选 Raft 的原因：

1. spec 和安全证明现成，换实现只需要移植、插桩、对接，最贵的部分已经付过；
2. 顺带检验"spec 足够抽象、没有迎合 raft-rs"：第二个实现哪里对不上，就说明 spec 哪里还是 raft-rs 的形状
   （和 `raftrs/roadmap.md` 里 A9-2 之前的"spec 精简"一项互相印证）。

这条线不占 `slate.md` 的四个名额（那份名单为了回答"方法是不是只对 Raft 有效"，故意没有第二个 Raft）。

## 筛选条件

- 协议逻辑自己实现，不是包装 raft-rs / openraft；
- 核心同步（我们的方法对 async 代价很高；异步只能在"动作开头等待"时才便宜，见 roadmap 的讨论）；
- 有一定用户或关注度，不是零用户的论文原型或课程作业。

## 做法

`gh search repos raft --language=rust --sort=stars` 取前 60 个，浅克隆其中十几个，统计非测试 `.rs` 的
行数、`async fn` / `.await` 个数、Cargo 依赖（是否依赖 raft / openraft / tokio）、功能关键词计数、仓内
`.tla` 文件。功能判断来自关键词计数和 README，**没有细读代码**；动工前第一件事是读核心文件，确认协议
变体与我们 spec 的差距。克隆在会话 scratchpad 的 `raftsurvey/` 下。

## 候选

| 项目 | 非测试代码 | 结构 | 功能 | 情况 |
|---|---|---|---|---|
| **sile/noraft** | 约 6,000 行（`node.rs` 2,699、`log.rs` 1,509、`quorum.rs` 617） | 同步，`no_std`，不做 I/O：节点只产出一串动作（设置超时、保存 term / 投票、广播 / 发送消息、追加日志、安装快照），由调用方执行，形状接近 raft-rs 的 Ready | 成员变更（joint 相关关键词 74 处）、快照、读请求 | crates.io 2026-02 发布（0.7.1，下载约 4,400），是作者 2024 年 `raftbare`（下载约 9,000）的后继；54 stars；自称"除少数优化外是 Raft 论文的直接实现"；有 property-based 测试（`pbt/`） |
| **erikgrinaker/toydb** | Raft 部分约 3,600 行（`node.rs` 2,219、`log.rs` 691） | 同步，基于 `step` 的状态机，0 async | 选举、复制、读请求；无成员变更、无快照 | 7,300 stars；教学用分布式 SQL 数据库，作者做过 CockroachDB；代码质量高、场景测试全 |
| **frugalos/raftlog** | 约 3,800 行 | 同步但基于 futures 0.1 | 成员变更、快照 | 用于 frugalos 分布式存储；2021 年后无维护；49 stars |
| **andreev-io/little-raft** | 约 1,300 行 | 同步 | 基础功能 + 快照 | 450 stars；功能少 |
| **deventlab/d-engine** | 约 44,000 行 | async（478 个 `async fn`、698 处 `.await`） | 很全：成员变更、learner、快照、读请求 | **作者自己写了 661 行 TLA+ spec**（`tla/Raft.tla`）；2025-03 创建；53 stars |

排除：minikv（依赖 raft-rs）、rockraft / octopii（依赖 openraft）、sorock、spacewalkhq/raft-rs、
raft-lite、one-file-raft（async 且无 TLA+，或过小）；openraft、async-raft 见 `openraft.md` / `async-raft.md`。

## 建议

1. **首选 noraft。** 形状和 raft-rs 几乎一样，方法可以直接套；协议逻辑完全自写，还有作者自己的优化；年轻、
   单人维护，但有真实下载量；6,000 行，估计 1–2 周（只做选举和复制时更短）。
2. **其次 toydb。** 结构同样合适、功能更少，找到 bug 的概率低，但读者多，找到任何问题都有说服力。
3. **d-engine 作为后备。** 看点是作者自己的 TLA+ spec，可以试"直接用作者的 spec"这条路线
   （`spec-sourcing.md` 的路线 B）；async 代码量大，代价高。

## 排期上的依赖

- 放在 raft-rs 的"spec 精简"之后：先把 spec 整理抽象，再拿第二个实现去对，才能说明 spec 没有迎合 raft-rs。
- noraft 的成员变更是 joint 式，要纳入成员变更的话等 raft-rs 的 A9-2 之后；只做选举和复制，spec 精简完就能开始。
