# NutCore 指令集一致性证明

后续验证范围由DUT原有 `Frontend.hasCSR` 限制：仅过滤计数、时间和性能监测CSR及其控制项，保留芯片标识、PMP、mcounteren/scounteren和普通特权CSR。当前175个地址中过滤65个、允许110个，34项CSR状态比较不变；4096个地址的本地遍历检查通过。参考模型的排除开关、指令跳过和额外同步逻辑已撤回；现有前端输入假设沿用原接线，无新增assume语句。自动计数实验和本次新增测试源码也已移出交付范围。原91条证明仍保持旧冻结边界，尚未重生成新范围模型；见[范围说明](riscv-spec-core/docs/new-reference-repairs.md)。


新版参考模型证明已验收 **91/91 条：7 条无条件、84 条条件证明**，证明提交为 [`bac18b68`](https://github.com/chenjie35335/nutshell-coq/commit/bac18b6822b297dfd863ea1609380414ce42e683)。逐断言条件见[当前验证说明](verification/README.md)，DUT、参考模型和检查器的问题分类见 [MISMATCH.md](verification/MISMATCH.md)，详细源码与局部证明依据见 [MISMATCHES.md](verification/MISMATCHES.md)。条件通过不表示所有原始无条件断言成立，也不等同于独立证明参考模型符合全部 ISA 规则。

2026-12-19的[参考源码后续修复](riscv-spec-core/docs/new-reference-repairs.md)已提交为 `d0a14a41d3931922fa98ae6e894dbd5c050ef75a`（20项回归通过）。下列统计与91条验收仍绑定 `f885c55` 及其冻结生成电路；修复后源码尚未重生成、重证明。

## 新参考模型证明统计

范围为原前端假设允许的 RV64IMC、175 个参考 CSR 地址上的六种 Zicsr 形式、U/S/M、MRET/SRET、同步异常及配置的 Sv39 路径；34 项 CSR 状态检查与175个执行地址分开统计。实际周期0复位，后续不复位；未向 DUT 添加 assume。新版 checker 去掉旧版12条 TLB 辅助检查并新增2条访存异常检查，因此101变为91，不代表两版检查集合等价。

| 项目 | 新参考模型重证明 |
|---|---:|
| 已验收原断言 | 91/91：7条无条件、84条条件证明 |
| 参考模型提交 | `f885c55ad3964bbbead0f3edf3469cbb48ec85ee` |
| firrtl2coq 提交 / 分支 | `cf765cfb655e7a3bb15146153d6c608cee2dba82` / `lyc-fix-prop` |
| 统计起点 UTC | 2026-12-16 08:11:03.794，新版重证明目标建立 |
| 统计截止 UTC | 2026-12-18 01:37:56.048，最后一组递归内核检查结束 |
| 阶段历时，含编译与等待 | 149,212.25秒，约41.45小时 |
| Input tokens，包含缓存输入 | 8,977,384,988（8,977.384988 M） |
| 非缓存输入 | 62,656,574（62.656574 M） |
| Cache read tokens | 8,914,728,414（8,914.728414 M） |
| Output tokens，包含推理 | 14,358,105（14.358105 M） |
| 其中 reasoning output，已包含在 Output 中 | 4,954,857（4.954857 M） |
| Cache write tokens | 日志计数为0；计费口径未确认 |
| 纳入用量的活跃线程，含主 agent | 9个；检查根线程及其递归后代共69个线程 |
| 最终采用的12组完整递归内核检查 | 各组历时合计18,403.86秒，约5.11小时；不是阶段历时 |
| 最后31条 GPR 的完整内核检查 | 3,202.18秒，约53.37分钟；4,197个输入文件复核无变化 |
| 默认构建闭包内的证明 Coq | 226,830行、1,447个文件 |
| firrtl2coq 生成的 Coq | 104,320行，`verification/NutCore.v`计一次 |
| 参考模型 core/checker Chisel/Scala | 4,894行、23个文件，按参考提交统计 |
| DUT Chisel/Scala | 未按新口径重统计；旧版11,482行含超标量，不用于本轮比较 |

用量取主线程及全部递归子线程的累计计数差值，只计上述时间区间内的 token 事件；包括证明生成、修复、编译、监控、调度、探索及同期文档工作，不按任务或耗时比例扣减。缓存输入是 Input 的子集，推理输出是 Output 的子集，均不重复相加；M为10⁶ tokens。区间边界精度受 token 事件时间限制，截止后的提交、推送和本次统计整理不计入。41.45小时是日历历时，不能称净证明时间；此前系统报告的260.4小时跨越旧目标，不作为本轮数据。

代码行数包含空行和注释。证明行数只计 `_CoqProject` 实际选择的证明文件，不把Git历史中的旧稿算成本轮有效证明，也不重复统计104,138行的生成前缀。参考模型行数包含 core/checker 文件中的未选配置分支，不是实例化语句数。未改变旧三阶段统计口径，也未按未经确认的模型单价估算费用。

所有端点均完成正常 Coq 编译、实际 `Print Assumptions` 审计、完整递归 `coqchk` 与独立输入复核。生成电路保持原样，仅7条无条件原断言的 `Admitted.` 行替换为证明调用；其余84处原始 admission 按要求保留，条件定理放在 `verification/proof/`。最终12组的源码交付核对覆盖2,320份非 opam 源码，无缺失或字节差异。可复核统计和检查收据保存在仓库外 `nutshell-coq-work/new-reference/fixed-reference/`，避免将日志和编译产物放入证明目录。

## 历史记录

旧三阶段的101条断言、统计及条件见[冻结版本 README](https://github.com/chenjie35335/nutshell-coq/blob/5c924469f513e9ae8e24dc48773db078235a51b2/README.md)。清理前的完整文档和旧证明可从 [`79768eda`](https://github.com/chenjie35335/nutshell-coq/tree/79768edadbbbaeedf411f0cc4bab332e8e3dafb4) 获取。当前工作树仅保留新版91条断言构建闭包所需的证明源码和生成模型。
