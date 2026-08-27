# Ghost Log 实验：在 tikv/raft-rs 上验证方案可行性

配套设计文档：[`docs/ghost-log-refinement-design.md`](../../docs/ghost-log/ghost-log-refinement-design.md)

本目录是该文档中所有数字的来源。对象是 `github.com/tikv/raft-rs` @ `ad13f3d`
——TiKV 使用的**共识核心 crate**，不是 TiKV 数据库本身。

---

## 目录

```
instrumentation/
  ir_trace.rs        ghost log 记录器（90 行），拷进 raft-rs/src/
  apply.py           自动打补丁：mod 声明 + step() 包装 + //@ 标注（幂等）

extractor/
  Cargo.toml
  src/main.rs        syn 符号执行提取器（280 行）
                     跑在【未经修改的】Rust 上——不需要 Verus，只需要能解析

analysis/
  analyze_ir.py            确定性检验：标记状态够不够决定行为
  analyze2.py              非确定性分层：出在状态还是只在输出
  analyze3.py              差分 vs 赋值；丢掉未标记状态的代价
  difftest.py              ★ guard 差分测试——25.1% 不健全就是这里发现的
  collect_annotations.py   设计③：从 //@ 标注收集 IR + 验收
  assemble.py              标注组装成完整 IR + 打印成 TLA+
  gen_tla_from_trace.py    ✗ 反例：从 trace 生成 IR。保留是因为它失败的方式就是论据
```

---

## 复现

```bash
# 1. 取目标代码
git clone --depth 1 https://github.com/tikv/raft-rs.git
cd raft-rs && git log -1 --format=%h        # 期望 ad13f3d；换版本则锚点可能失配

# 2. 打插桩补丁（协议逻辑 0 行改动）
cd .. && python3 instrumentation/apply.py ./raft-rs

# 3. 跑 raft-rs 自带的测试，收集 log
cd raft-rs
IR_TRACE=/tmp/ir.jsonl cargo test --package harness
wc -l /tmp/ir.jsonl                          # 期望 ~62,373 条

# 4. 分析
cd ..
python3 analysis/analyze_ir.py /tmp/ir.jsonl
python3 analysis/analyze2.py  /tmp/ir.jsonl
python3 analysis/analyze3.py  /tmp/ir.jsonl
python3 analysis/difftest.py  /tmp/ir.jsonl          # ★ 25.1% -> 0% 那个

# 5. 静态提取（不读 trace，只读源文件）
cd extractor && cargo run -q -- ../raft-rs/src/raft.rs

# 6. 标注方案（设计③）
cd .. && python3 analysis/collect_annotations.py raft-rs/src/raft.rs /tmp/ir.jsonl
python3 analysis/assemble.py raft-rs/src/raft.rs

# 7. 反例，看它怎么失败
python3 analysis/gen_tla_from_trace.py /tmp/ir.jsonl | grep "term' ="
```

第 5 步值得单独注意：**提取器完全不碰 trace**。把 `/tmp/ir.jsonl` 删掉再跑，输出一模一样。
它唯一的输入是 `.rs` 源文件，唯一的依赖是 `syn`。

---

## 标记了什么

```rust
term, vote, role, leader_id, lead_transferee, pending_conf_index   // RaftCore 的 6 个标量
```

**故意不标**：`raft_log`（横跨 `Storage` trait + `unstable`）、定时器、配置项。

这个选择决定了模型能查什么：Election Safety 可以；Log Matching / Leader
Completeness / State Machine Safety 都依赖日志，查不了。

---

## 预期结果

| 检验 | 数字 |
|---|---|
| 插桩成本 | ~140 行，一处包装，200 个自带测试全绿 |
| IR 记录数 | 62,373 |
| 抽象充分性 | 24,290 组中 23,780 完全确定（97.9%）；选举相关 99.8% |
| 非确定性分布 | 只在输出 468 组（1.9%）；状态 42 组（0.2%），集中在 `MsgAppendResponse` |
| 完备性扫描 | 17 处对标记字段的写，标注 3 个 action 后漏标 16 处，全部命中 |
| **guard 差分测试** | **入口状态求值 271/362 → 25.1% 不健全；符号执行后 301/301 → 0%** |
| 过近似松弛度 | 静态 guard 允许 429 次，实现实际拒绝 65 次 → 15.2% |
| 差分 vs 赋值 | 授予投票按差分分成 11 类，按赋值只有 2 类 |
| 从 trace 生成 | 词表缺一条 `term := term+1`，action 数 26 → 10,591 |
| 标注方案 | 35 行标注 → 7 actions + 5 effects；301/301 复现，0% 不健全 |

---

## 那个 25% 是怎么回事

把 `raft.rs:1540` 的 `can_vote` 一字不改抄下来当 guard，在 action **入口状态**上求值，
362 次授予里 91 次不满足。

根因：`step()` 在判断 `can_vote` 之前，已因 `m.term > self.term` 执行了

```
become_follower(m.term, INVALID_ID)  →  reset(term)  →  self.vote = INVALID_ID
```

**guard 读的是 action 内部的中间状态**，和入口隔了 75 行、三层调用。

两种修法都到 0%：

- **符号执行**（`extractor/`）——沿调用链代入，`can_vote` 自动化简成 `TRUE`
- **就地标注**（`collect_annotations.py`）——标注写在现场，读的自然就是此刻的状态，
  而且天然把 action 切成 `StepDown ∘ GrantVote` 两段

这条实测有两个含义：离开代码现场手抄 guard 会**系统性**出错；而现成的测试套件
就是有效的验收集，跑一次 0.36 秒就能定位到具体的设计缺陷。

---

## 为什么"不要求 Verus 可验证"能成立

```
                       整个 raft.rs      状态+消息切片
行数                    2,966             289  (9.5%)
迭代器链                  154               1
闭包                      103              17
unwrap/expect/panic       202               0
slog 宏                    87               1
```

154 个迭代器链里只有 1 个落在切片内，202 个 unwrap 一个都没有——它们全都不碰协议
状态，按"读写标记字段 + 收发消息"切片天然把它们排除了。

提取器对切片外的一切标 `Opaque` 并**丢弃相关的 guard 合取项**（过近似，安全方向），
所以它不需要理解 protobuf 生成类型、`Raft<T: Storage>` 泛型、闭包——只需要跳过它们。

（若把 `raft_log` 也标记进来，切片从 289 行涨到约 2,870 行，要拉进整个
`raft_log.rs` 1,904 行 + `log_unstable.rs` 556 行。）

---

## 已知问题

- **`apply.py` 的锚点绑定 raft-rs @ ad13f3d。** 换版本可能失配，脚本会报错而不是静默跳过。
- **提取器只走 `MsgRequestVote` 一支**，`step_leader` / `step_follower` 那两千行没碰。
- **提取器输出 38 条 action，偏多**——guard 没做化简（`(m.term > term)` 与
  `(term != m.term)` 冗余共存），加个蕴含消解应该能压到个位数。
- **丢弃 Opaque 合取项目前是静默的**（只输出一行计数）。按设计文档 §4.3，应该逐条
  列出成为 TCB 清单——这是待办。
