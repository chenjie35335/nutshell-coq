# NutCore 新版参考模型验证

后续验证范围由DUT原有 `Frontend.hasCSR` 限制：仅过滤计数、时间和性能监测CSR及其控制项，保留芯片标识、PMP、mcounteren/scounteren和普通特权CSR。当前175个地址中过滤65个、允许110个，34项CSR状态比较不变；4096个地址的本地遍历检查通过。参考模型的排除开关、指令跳过和额外同步逻辑已撤回；现有前端输入假设沿用原接线，无新增assume语句。自动计数实验和本次新增测试源码也已移出交付范围。原91条证明仍保持旧冻结边界，尚未重生成新范围模型；见[范围说明](../riscv-spec-core/docs/new-reference-repairs.md)。


当前正式验收 **91/91**：7 条原命题、84 条最终条件证明。全部端点均已按下述边界完成正常编译、实际假设审计、完整递归内核检查和冻结输入独立复核；最终31条 GPR 检查耗时约53.4分钟，复核4,197个输入文件，未发现变化。

参考源码后续修复提交为 `d0a14a41d3931922fa98ae6e894dbd5c050ef75a`（20项回归通过），见[修复说明](../riscv-spec-core/docs/new-reference-repairs.md)。本页91条结果、条件和源码行数对应冻结参考 `f885c55`；当前子仓库的后续修复尚未重新生成电路或迁移证明，不能直接继承这些验收结论。

## 范围与文件

采用修复后的参考源码 `f885c55`，覆盖实际前端假设允许的 RV64IMC、175 个参考 CSR 地址上的六种 Zicsr 形式、MRET/SRET、U/S/M 状态、同步异常及配置的 Sv39 路径。175 个地址、DUT 的37项读地址表、checker 的34项 CSR 比较不是同一个集合。前端未放行 A、FENCE.I、SFENCE.VMA、WFI，不将它们计入范围。

实际周期0的 reset 为1，之后为0；由 firrtl2coq 的 `--formal --startup-reset reset` 运行器执行。形式化初始化与周期0分开。未新增 DUT assume；`CheckerWithResult` 仅转发接口，由 `CheckerWithState` 比较状态和事件。

- [原始电路](NutCore.lo.fir)、[生成的原断言](NutCore.v)：共91条，编号90是前端假设。只替换7条已证原命题的单行 `Admitted.`，其余原始 admission 保留。
- [生成模型前缀](generated/FixedNutCoreModel.v)：原文件首个引理之前的26,410,274字节原文；证明导入该前缀，避免循环依赖。
- [新版证明](proof/Fixed/)：仅证明代码；编译产物保存在外部构建目录。[构建清单](../_CoqProject)只构建91条原断言端点的实际依赖闭包（1,477个源码目标）；未使用的旧稿和旧生成前缀已移出工作树，可从Git历史获取。
- [MISMATCHES.md](MISMATCHES.md)：分别记录 DUT、参考实现及 checker 的差异，区分源码分析、局部例子与复位可达反例。
- 前三阶段统计和成本见[仓库 README](../README.md)；历史冻结证明见[5c924469](https://github.com/chenjie35335/nutshell-coq/tree/5c924469f513e9ae8e24dc48773db078235a51b2/verification)。旧模型结果不计入本版完成数；前三阶段费用不冒充本版统计。

## 当前验收

| 原断言 | 内容 | 已验收 |
| --- | --- | --- |
| 40–43 | 四个只读标识 CSR | 4条原命题 |
| 76 | x0 | 1条原命题 |
| 88、89 | LSU 分类、ALU 编码 | 2条原命题 |
| 0–5、78–80 | TLB 响应与三级 PTE 地址 | 9条最终条件证明 |
| 6–10 | 五个 event 字段 | 5条最终条件证明 |
| 23、39、44 | SSTATUS、MSTATUS、MISA | 3条最终条件证明 |
| 81–87 | 内存数据、宽度、地址及异常互斥 | 7条最终条件证明 |
| 91 | IBF 输入协议 | 1条最终条件证明 |
| 45–75 | 非零 GPR | 31条最终条件证明；[证明入口](proof/Fixed/RFPortJointAncestry.v) |
| 27、32 | SCAUSE、MCAUSE | 2条最终条件证明 |
| 11–18、20、24–26、28、31、38 | PMP、scratch、STVEC、SCOUNTEREN、SEPC、trap value | 15条最终条件证明 |
| 19、21、22、29、30、33–37 | 其余 CSR | 10条最终条件证明 |
| 77 | PC | 1条最终条件证明 |

每项验收均要求：对应当前源码和依赖的正常 Coq 编译、实际 `Print Assumptions` 审计、完整递归 `coqchk`、冻结输入的独立哈希复核，以及最终条件的语义审查。仅有内部信号来源的 iff、暂未消去的旧 GPR/PC/CSR 对齐前提或全前缀假设，不满足此标准。

## 最终条件证明的条件

以下均保留该版本的原始使能、比较位宽和命题。条件只约束实际观察到的来源；无关窗口及被后续写入覆盖的差异允许保留。条件定理本身无新增 admission；原始无条件命题若未证明，仍保留其 `Admitted.`。

| 原断言 | 条件含义与证明入口 |
| --- | --- |
| 0–5 | 最终观察前一拍的实际 TLB 响应字段，与实际选中的读报告来源一致。valid 要求对应报告有效；地址、数据缺少报告来源时，允许被比较字段恰好为默认零。不关闭分页或异常。[具名端点](proof/Fixed/TLBReadFinalAssertions.v) |
| 78–80 | 仅在相应页表地址比较使能时，真实 SATP/PTE 报告来源的低20位 PPN 和该层9位 VPN 与参考来源一致，参考 PPN 高24位为零；缺少报告时允许相关参考字段为零。不要求整字 SATP、请求身份或 GPR 前态相等。[最小端点](proof/Fixed/MemoryPayloadMinimal.v) |
| 6 | 实际发射指令历史匹配参考事件报告格式：无事件为零，参考取指失败时为 NOP `0x13`，正常事件取低32位并要求 DUT 报告高32位为零。[事件端点](proof/Fixed/EventReplayArchitectural.v) |
| 7 | 实际发射 PC 的39位符号扩展，与复位及退休历史重放的参考异常 PC 对应；无事件时按原报告格式比较。[事件端点](proof/Fixed/EventReplayArchitectural.v) |
| 8、10 | 根据实际程序字、权限、对齐、PTE 和无效值选择，最高优先同步原因及实际送达决策对应。不要求所有低优先级异常标志逐位相同，也不将参考 PTE 固定为 DUT 的值。[事件端点](proof/Fixed/EventReplayArchitectural.v) |
| 9 | 最终原比较使能时，两拍前实际捕获未启用或捕获的中断优先编号为零；这不等于历史上没有 IRQ 请求。[中断编号端点](proof/Fixed/EventInterruptRunScope.v) |
| 44 | 实际最后生效的 MISA 更新经64位归一化后为参考保持的复位字 `0x8000000000141105`；不要求所有历史写都满足。例如先写0、再写回复位字，较早且未被观察的差异可被覆盖。[MISA 端点](proof/Fixed/RFPortJointMisaVisible.v) |
| 23、39 | 两侧各自真实的软件写、陷入、返回和复位历史，在最终被比较的位上产生相同可见结果；允许旧值不同或后续覆盖，不将当前 CSR 已经相等作为前提。[状态 CSR 端点](proof/Fixed/RFPortJointStatusVisible.v) |
| 27、32 | 两侧分别回放实际同步/中断陷入编号、六种 CSR 操作、复位与保持。保留 IRQ 编号零时的最高位、各自旧值及操作数，允许后写覆盖；只比较原使能处最终可见完整64位字。[Cause 端点](proof/Fixed/EventReplayCauseISA.v) |
| 11–18、20、26、28、38 | 每侧按自己的六种 CSR 操作、权限、旧值、寄存器或立即数来源回放软件更新，保留复位、保持和最终观察延迟；最终完整64位字一致。PMP 比较通过不单独证明锁定和 WARL 规范。[软件 CSR 端点](proof/Fixed/EventReplayPlainISA.v) |
| 25 | SEPC 各自回放软件更新及 S 陷入保存：DUT 保存39位执行 PC 的符号扩展，参考保存其当前 PC；不假设两侧早先 PC 相同，允许覆盖。[SEPC 端点](proof/Fixed/EventReplaySavedPC.v) |
| 24、31 | STVAL/MTVAL 各自回放软件更新和实际异常优先级：保留清零、未提交页故障副作用、取指 PC/PC+2、访存地址及跳转未对齐目标；最终完整64位字一致，不全局禁止异常。[异常值端点](proof/Fixed/EventReplayFaultISA.v) |
| 19 | SATP 按各自的软件写和权限回放：DUT 只接受合并旧值后候选 MODE 为0或8，参考保留自己的实际写入策略；最终完整字一致即可，允许先前差异被覆盖。[SATP 端点](proof/Fixed/EventReplaySatpISA.v) |
| 21、22、34、35 | 分别回放 MIP/MIE 的软件更新与保持，包含 S 视图写入、DUT 窄位取反及参考 `0xaaa` 掩码。SIP/SIE 仍按原 checker 比较完整后备字，不只比较S可见位，也不全局禁止中断。[中断 CSR 端点](proof/Fixed/EventReplayIRQISA.v) |
| 29、30、36 | MIDELEG、MEDELEG、MCOUNTEREN 使用各自六种 CSR 更新、权限和旧值；保留 `0x222`、`0xbbff` 与全字写入的实际策略，最终完整字一致。[委托端点](proof/Fixed/EventReplayDelegISA.v) |
| 33、37 | MEPC、MTVEC 分别回放软件更新及实际陷入 PC，保留参考保护位和 MISA.C 决定的 IALIGN 读取规则；不预设两侧早先 PC 相同。[保存地址端点](proof/Fixed/EventReplayGuardISA.v) |
| 77 | 最后捕获的实际发射 PC 经39位符号扩展，与参考从复位向量按退休、陷入、顺序步长、跳转及返回重放的当前游标，在原观察处完整64位相同；允许较早差异在重定向后恢复。[PC 端点](proof/Fixed/EventReplayPCChoices.v) |
| 45–75 | 非零 GPR 的两侧旧文件分别从严格更早的实际历史回放；按实际选中的 IMC 算术（含 M 的除零、溢出和 W 类）、加载、六种 CSR 读及链接写入计算最终64位字。前递取已证明归属的旧文件，不假设两侧旧 GPR 相等。只有原观察处最后可见结果须一致，允许较早差异被覆盖或不同输入恰好产生同值。[递归寄存器端点](proof/Fixed/RFPortJointAncestry.v) |
| 81 | 真实存储数据来源按生成 checker 原有的有效字节掩码比较。[数据端点](proof/Fixed/MemoryPayloadReplayFields.v) |
| 82、85 | 实际请求宽度与参考实际选中访存行的宽度对应。[宽度端点](proof/Fixed/MemoryPayloadSizeEndpoint.v) |
| 83、86 | 原始完整64位地址的来源结果一致；保留翻译、旁路、等待及替换，不假设源操作数或请求身份相同。[地址端点](proof/Fixed/MemoryPayloadLocations.v) |
| 84、87 | 参考成功访存不与真实接受的 EX 同步异常或允许中断产生冲突；不全局禁止异常或中断。[异常端点](proof/Fixed/MemoryPayloadCausesISA.v) |
| 91 | 仅约束最终实际进入 IBF 的 FIFO 队首：非复位、Idle/Extra、输入有效、偏移6且为32位指令时，来源预测标记 bit2 或 bit3 为真，包含同拍 flush。[IBF 端点](proof/Fixed/IBF91RunScope.v) |

GPR 条件的局部例子：若一次 CSR 读使两侧 x5 不同，在观察前又用 `ADDI x5,x0,0` 将两侧都覆写为0，则较早差异不限制本次 x5 比较。读 `mcycle` 时则按各自真实计数历史判断旧值，不禁止全部 CSR 或 M 指令。例子说明条件含义，不声称已经构造从复位可达的故障轨迹。

这些结论证明的是冻结 DUT 与参考实现的原始比较。在参考模型也存在缺陷时，双方比较通过不自动等于独立的 ISA 正确性。例如参考 Sv39 非规范地址检查恒真、ITLB PTE 输入未接和超级页掩码问题，均单独记录于 [MISMATCHES.md](MISMATCHES.md)。局部不一致例子不冒充完整可达反例。

旧版101条变为新版91条，是 checker 去掉12条 TLB 辅助清零检查并增加2条访存异常检查的结果；GPR、CSR、PC 和 event 数量没有减少，证明没有删除原断言。
