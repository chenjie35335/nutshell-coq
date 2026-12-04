# 有序流水线历史：实际接口与缺口审查

本记录是源码审查，不是新增 Coq 编译或断言完成证据。定理存在与已通过编译须分别检查对应日志；尤其新 EX valid/组合桥接文件不能仅凭本表认定通过。

## 当前验证状态补充（2026-12-04）

下文保留接口与缺口分析；其中较早的运行状态由此段更新：

- `ScoreboardCoverageStep` 的一般周期保持性已经 coqc 通过，三个审计端点 Closed，见 `scoreboard-coverage-step-compile-result.json`。`ScoreboardSecondEdgeBase` 也已通过；`ScoreboardCoverageHistory` 也已 coqc 通过，四个端点 Closed，建立任意真实成功执行的覆盖性质；见 `scoreboard-coverage-history-compile-result.json`。该新历史模块尚未递归 coqchk。
- `EXWBTokenConservation`、`CheckerValidInitialization`、`EXWBCheckerTokenStep` 已通过 coqc；它们证明局部 token 数量、初始化及真实相邻周期的槽位有效性。`EXWBCheckerTokenHistory` 已 coqc 通过，三个端点 Closed；完整 TokenOrder 模块仍待编译，有序提交和架构状态对应尚未闭合。
- `ReferenceRFSharedInitialization` 与 `EXPipelineStateTransition` 已通过递归 coqchk，见 `reference-rf-initialization-ex-stage-kernel-result.json`。`ScoreboardCoverageBase`、`SharedRFInitialCorrespondence`、`WBUBubbleReferenceSharedHold`、`PCWidthObservation`、`PipelineFlushCoherence`、`PipelineResetCoherence`、`ScoreboardIssueEvent` 已通过另一项递归检查，见 `scoreboard-rf-pc-local-contracts-kernel-result.json`。这些检查不覆盖后续的新历史模块。
- 用户优先范围为原始断言 6–82。40–43 的四个只读 CSR 正在独立闭合；该分支不替代 RF/PC/访存/事件所需的联合不变式。辅助引理通过不能计作原始断言完成。

## 时序基准

`backend/ooo/Backend.scala:684–685` 连接 ISU→EX 与 EX→WB。`utils/Pipeline.scala:23–32` 的优先级为 reset、flush、capture、consume、hold；payload 则是 `RegEnable(left.bits, left.valid && right.ready)`，flush 不禁止 payload 捕获。

定义参考 current 为 R，当前延迟 checker commit 为 C，则物理 RF 应对应 `step(R,C).reg`（invalid commit 为恒等），而不是 R.reg。WB、EX token 比 C 年轻；目标 issue 的语义前态需计入这两个较早 producer。`seq/WBU.scala:105–107` 使用 RegNext 提交；`Checker.scala:202–205` 比较物理 RF 与参考 next。

## 现有接口精确对应

| 路径 | 文件/定理 | 实际前提及结论 | 缺口 |
|---|---|---|---|
| ISU→EX 指令 | DUTIssueInstructionContract.issue_instruction_two_views | capture8324非零；下一7678=fit64(本周期8378) | DUTIssueInstructionHold 已证明未捕获保持及总转移；coqc 通过 |
| ISU→EX rd/wen/FU/op | DUTIssueControlContract.issue_controls_two_views | capture8324非零；下一7962/7963/7967/41617分别来自8332/8333/8337/8336 | DUTIssueControlHold 已证明保持及总转移；coqc 通过 |
| ISU→EX operands | DUTIssueOperandContract.issue_left_two_views / issue_right_two_views | capture8324非零；下一7574/7572来自8326/8325 | DUTIssueOperandHold 已证明保持及总转移；payload传递仍不等于语义正确 |
| EX valid | EXValidTransition.valid_next_transition / valid_transition_two_views | 无额外分支前提；reset1297或flush8381清零，capture8324置位，否则consume8384清零，否则保持fit1旧7680；两周期连接8009 | EXValidTransition 与 EXPipelineStateTransition 均已 coqc 通过；后者组合 valid 与所列 payload 的保持/捕获，不含 PC |
| EX→WB 控制 | WBUControlFields.control_fields_two_views | capture8256非零；下一7879来自7967、8027来自7962、7875来自**有效wen41698** | 无capture保持未发现；不要把原始wen7963等同41698 |
| EX→WB 指令 | WBUInstructionContract.wbu_instruction_two_views | capture8256非零；下一7920=fit64(本周期7678) | 无capture保持未发现；有效性需独立证明 |
| EX→WB ALU数据 | ALUWritebackPipelineContracts.pipe_two_real_cycles | 两次成功eval及capture8256非零；下一7452=fit64(本周期41695) | 仅ALU lane，非所有FU数据 |
| WB数据选择 | WBUALUContract.wbu_alu_successful_evaluation | 成功eval、WB FU7879=0；8025=fit64(7452) | LSU/MDU/CSR选择及语义结果需另证 |
| EX转发→下一WB | DUTALUForwardWriteback.alu_forward_to_next_wb_data | 相邻views及eval，issue capture8324、EXvalid8009、FU7967=0、EXflush7951=0；下一8025=当前8017 | coqc通过（session9410，源码hash已核对）；数据结论不保证WB有效 |
| 同上有效token | DUTALUForwardWriteback.alu_forward_to_next_valid_wb | 上述条件再加reset1297=0、WBflush8320=0，得到下一7921=true | coqc通过，见dut-alu-forward-writeback-compile-result.json；两种flush不可不经连接证明直接合并 |
| WB valid | WBUValidTransition.valid_next_transition / valid_transition_two_views | 下一valid为!reset1297 && !flush8320 && capture8256 | WBU无capture就是bubble，不是保持有效token |
| WB→checker指令 | GeneralCommitObservation.reference_instruction_two_views_general | 相邻actual views；9773是上一7920经64/32位fit和extract的结果 | 不要求valid，故不能由payload存在推出提交发生 |
| WB→checker valid | 同文件 reference_valid_two_views_boolean / reference_valid_two_views_reset | reset7922关闭时传递7921布尔值；reset开启时清零 | 需将WB身份、PC和valid放入同一token关系 |
| WB bubble→参考RF保持 | WBUBubbleReferenceHold.wbu_bubble_reference_operands_hold | 三views；v0 reset7922=0、valid7921=false、v1参考reset8902=0；v2 x2/x3=v1 | 仅两条RF lane，不是完整架构状态保持 |

`DUTIssueCaptureProgress.ICP.issue_capture_with_live_ex_advances_wb` 提供关键握手约束：issue capture8324且EXvalid8009，推出WB capture8256。它阻止在occupied EX尚未前进时无条件替换EX token；但仍须结合EX/WB valid及flush证明“未重复、未丢失”的逻辑。

## 已完成接口：EX指令在未捕获时保持

下面的实际两周期保持接口已完成，不引入 ISA 对应假设：

```coq
forall choices p0 p1 older i0 s0 i1 s1
 (v0 : edge_view choices p0 older i0 s0)
 (v1 : edge_view choices p1 s0 i1 s1),
 is_zero (acc 8324 (lane_store v0)) = true ->
 acc 7678 (lane_store v1) = fit (Fuint 64) (acc 7678 (lane_store v0)).
```

以上是省略命名空间及编号类型注解的具体陈述。保留fit避免额外假设任意v0的当前位宽；若增加更前一actual view，可用前次next的fit证明位宽后消去fit。

实际证据位于 `DUTIssueInstructionBindings`：寄存器7678、decl55996、driver56724；节点stmt56051为 `7677 = mux(8324,8378,7678)`。现有 capture_instruction 只选择true分支；新定理应从同一节点/driver选false分支，再复用 `ActualRegisterLane.lane_current_carry`。此payload定理无需reset/flush前提，因为复位/冲刷作用于valid；要得到**有效token保持**，再要求v0 reset1297、flush8381、capture8324、consume8384均关闭，并结合EXValidTransition。

随后对四个控制字段和两个operand字段补相同保持接口，将其合并为EX token保持。避免逐个无关cone继续扩张：这些保持性质应抽成一个通用enabled-register false分支引理，再应用现有绑定证书。

## 尚不能据现有结果宣布有序提交

1. EXPipelinePCStateTransition 已通过 coqc，将 39 位 PC 与 EX valid/payload 捕获及保持组合；PCPipelineObservation 也已通过 coqc，连接实际 EX→WB 两 views 与 EX→checker 三 views 的 PC payload；尚无完整 EX/WB/checker token 身份及有序历史关系。仅 instr、rd 或 PC 相同仍不足以区分重复执行。
2. 捕获与保持需覆盖有效token所有分支；flush时payload仍可能更新，但对应token必须失效。
3. ALU forward使用原始wen7963，WB用有效wen41698；ALU已有局部修正引理，LSU故障、CSR wenFix仍需分别处理。
4. scoreboard必须保证无EX/WB转发且允许issue时没有未完成的更早写者。转发mux代数不能代替此条件。
5. x2/x3局部RF关系不足以归纳任意前序指令；前序指令可能读写其他RF、PC、CSR。需逐步扩充统一状态关系。
6. RFInitializationBase提供成功Initial求值下的零base，不推出外部真实复位周期，也不推出M-mode；不能直接给现有ADD端点补上priv=3假设。

更新：DUTIssueInstructionHold、DUTIssueControlHold、DUTIssueOperandHold、EXValidTransition 及 EXPipelineStateTransition 已通过 coqc，见各自 compile-result.json。EXPipelineStateTransition 的两个聚合端点 Print Assumptions 均为 Closed under the global context；该文件尚未单独做递归 coqchk。上述 PC、有效写使能、scoreboard 和架构状态归纳缺口仍未闭合。DUT 全 x1–x31 初始化/转移已通过递归 coqchk；参考模型全 RF 初始化也已通过 coqc，两端点 Closed；递归 coqchk 正在运行。
