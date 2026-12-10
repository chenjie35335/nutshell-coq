# 实际首后继 PC 条件边界审计

本次审计对象为 `IMPCObservedNetSuccessorBoundary.observed_first_successor_raw`，源文件保持冻结。结论：这是可供条件验收使用的实际事件边界；它既不是无条件硬件定理，也未证明为消费者所需的最弱条件。原始 assertion 完成数仍为 46/101，辅助引理不计入。本文不构造完整可达反例，不修改成功定义。

审计基线提交：`2bad0fd0a83665940d4b5712efaf0dab3ccde500`。对象模块已有 native coqc exit 0 记录见 [source-ready](im-pc-observed-net-successor-boundary-source-ready.json)。本文没有以该记录替代全依赖 kernel 验证。初始审计后已依主任务授权新增 overlay 并完成 native 编译，详见末节；现存其他编译进程保持运行。

## 原始事件与阶段

|对象|阶段及精确含义|
|---|---|
|`retired`、`E.retire_owner`|同一实际执行中的退休 WB；7922 为零时读取 WB token，并不自行要求该父 owner 已被 checker 观察|
|`P.stores retired owner = Some issue`、8378|该退休 owner 的实际 issue 源指令字，不能换用任意指令或 route|
|7919|`retired` 点的实际 WB PC|
|46586|`retired` 点的实际 saved target|
|`producer`|通过退休点的 `G.flow` owners 映射，绑定同一父指令最初 CF capture 的 cycle/store；另有实际 execution 和 capturing 证据|
|`first`|producer 的实际下一条 LoadQueue link；不是 retired 的下一条边|
|`captured`、51299|first 之后沿 safe_span 首次出现的 CF capture 及其实际 PC；允许它发生在父退休之前|
|`current`、`observed_capture`|该精确 child capture 经 owners 映射绑定到 WB owner，再由 `J.wb_observed` 要求下一实际边 checker_token 为该 owner 且下一拍 core reset 清零|
|46584|实际 redirect/cancel 相关信号；当前 raw 没有单独限制 retired 点该信号为零|

`F.capturing` 是 1343 reset 清零、47254 flush 清零、47215 valid 非零的合取。`safe_span` 逐条使用同一执行的实际 link，跨过的每个 before 点均无 CF capture 且 `Cancel.cancel=false`。因此“首后继”是父 capture 后的首个未被中途取消隔断的 CF，不能改述为“退休后首个 CF”。

## 成功等式与现有证明范围

raw 要求 `low39(normalized_successor(WB_PC7919, saved_target46586, owner_issue8378)) = low39(child_CF_PC51299)`。normalized_successor 对 JALR 明确清零 target bit0，branch/JAL 使用 saved target，其他指令使用实际 WB PC+4。它没有读取 reference PC、expected cursor，没有 joint invariant 参数，也没有对任意 route 的量化。但等式本身就是实际退休语义化后继与实际首个后继地址的净匹配要求，不能因未出现 reference 字样就视为已从 DUT 推出的事实。

`normal_head` 证明的是 raw 加 `RF.normal` 加该 child 的实际观察，推出 receipt successor 等于 child PC。`IMPCObservedNetHead.actual` 的 frontier 分支只在 normal 分支调用它；redirected 分支另走实际 redirect/even-receipt 证明。该结论还不等于无条件原 assertion45，更不替代 reference replay、RF、表示格式及联合执行归纳。

## 保留的真实路径

条件只检查最终净地址：中间 request、carry、prediction 或原因链可出现互相补偿的地址偏差，只要上述实际端点最终一致，不因单个局部 mismatch 被排除。

child 没有下一拍真实 checker 观察时不触发该要求；safe_span 中途发生 cancellation 时，该段不能提供本次首后继 witness。故未观察、终止及被取消的投机路径不被一刀切禁止。没有安装全局 no-BPU、全局偶 PC、无 dequeue 或每个局部 upper-PC 都相等的假设。

这些保留不证明边界已经最弱：父退休本身没有观察过滤，redirect 退休 tuple 也没有从量化中显式剔除。

## 与已有 mismatch 的对应

[stage-mismatch-register](stage-mismatch-register.json) 的 in-order BPU alias / non-BRU successor、offset2 force-load / Extra6 crossing、Wait2 retained resume 属于此净后继要求可能遇到的具体局部来源。offset2 force 的已证局部 iff 是原 PNPC.upper36 与原 inputPC.upper36 一致；应保留实际后续传播、取消及最终观察分析，不能把该局部 iff 直接提升成所有历史的环境限制。相关证据见 [force-first-CF](im-offset-two-force-first-cf-source-ready.json)、[Extra6 first-CF](im-extra-six-request-first-cf-source-ready.json)、[crossing compatibility](ibf-extra-pnpc-crossing-compatibility-source-ready.json)。

JALR odd metadata routing 与 reference 清零 bit0 的差异仍由精确恢复、取消和观察路径处理，不能添加 blanket even-JALR 限制。另一个独立问题是原45的64位 signed39 表示：本条件只比较 low39，不自动解决 reference CURRENT 的全64位格式；见 [observed-format](pc45-observed-format-boundary-source-ready.json)。上述均未认证完整可达的原45失败轨迹。

## 具体待收窄项及修复约束

1. **历史退休类别。** raw 量化所有满足 retire_owner 的 retired tuple；normal 消费者实际只需要其 normal provenance 分支。需要在新 provenance 层保存退休发生时 `46584=0` 或等价实际 normal-birth 分类，并在 birth/quiet/capture/payload 传播中证明；当前冻结 `RF.receipt_origin` 不保存此事实，不能凭名称 normal 推出。
2. **父观察。** raw 只要求 child 被观察。应先证明消费者使用的父 receipt 一定对应真实 checker 观察，或明确证明父未观察 tuple 的要求是冗余，才能给新边界增加父观察过滤。现在没有该冗余/不可达证明。
3. **消费范围。** 应定义与实际 normal frontier 消费等价、只含必要实际事件 witness 的新 raw 边界，再证明其足以供 normal_head 使用。不能简单把 `SF.normal` 或 joint record 放进公开 raw 前提来掩盖缺失 provenance；需先解出真实阶段证据。
4. **两方向强度比较。** 证明旧 raw 蕴含新候选，以及新候选足够支持全部现有消费者；若要声称等价或“最弱”，还需反向或必要性结果。没有这些结果时只能标记为候选条件验收边界。
5. **冻结策略。** 不改已验收源；在新模块引入 strengthened provenance/较小 raw 候选与桥，完成对应依赖闭包编译、声明审计和 kernel 验证后再由主任务决定接入。此次仅记录义务，不擅自收窄或放宽成功定义。

已有 NetBank、NetOriginal45、NetBankExecution、OriginalGPRNetInfrastructure 四适配 native exit 0 的证据在 [bank consumers](im-pc-net-bank-observation-consumers-source-ready.json)；本审计不重做这些桥，也不据此宣布最终 supported_run 已完成。

## 最小可执行补证路径

首轮只给 raw 增加历史 retired 的 NoRedirect guard，不同时增加父观察。用新模块定义一个 provenance overlay：`normal_origin` 保留原 receipt_origin 的同一组 retired/owner/flow/receipt/source witnesses，并附 `is_zero(acc46584 retired)=true`；`normal` 复用原 pending/adjacent；`frontier` 的 redirect 分支直接复用原 `SF.redirected`。定义新的 entry/carries 及 forget 投影到原 SF.carries。这样无需重做 actual successor ledger 或 coupled state。

出生点在 `IMPCExecutionFrontierNormalStep.actual` 的 Retire 分支：原定理已经持有 before 的 NoRedirect，只需在 `RF.actual_birth` 的实际同一个 before witness 上保存该字段。quiet/capture/payload 的新 overlay 证明仅搬运 origin，复用原实际 successor/payload 引理；bubble 保留 overlay，reset 清空 last，redirect 复用已有独立分支。接着新 normal_head 从 overlay 取历史 guard，实例化只在 guard 下要求等式的新 raw。为 normal/head/frontier/联合归纳添加新适配器，冻结模块不改；该路径仍需对新依赖闭包逐项验收。

现有 safe_span 不能直接提供此字段：它从 producer 的下一边开始，到 child capture 截止，而 retired 可以在该区间之外。旧 SF.normal 只保 origin 和 successor relation，并未保存 normal-birth 的分支分类；从名称或从当前步 NoRedirect 推历史 retired 的 NoRedirect 均不成立。该最小方案只解决这一项量化偏强，父观察与绝对最弱性仍是独立开放义务。

## 本轮新增实现与验证

上述最小方案已用三个新文件实现：`IMPCNormalRetirementFrontier.v`、`IMPCNormalSuccessorFrontier.v`、`IMPCObservedNormalNetSuccessorBoundary.v`。旧冻结定义未改。新 normal provenance 保存同一个退休 witness 的 NoRedirect；提供 forget 及 quiet/capture/payload、entry/carries 接口。redirected 精确别名旧 SF.redirected。新 raw 仅增加退休 NoRedirect 前提，`old_boundary_sufficient` 证明旧 raw 蕴含新 raw，因此新条件允许的状态空间不小于旧条件。新 normal_head 已从真实 overlay origin 取得历史 guard。

三模块均在 v114 正式一致依赖根派生的独立目录中 native coqc exit0；`Print Assumptions` 对 actual_birth、capture、normal_head 输出 Closed under the global context。记录见 [overlay source-ready](im-pc-normal-net-successor-overlay-source-ready.json)。这是源模块和孤立一致依赖验证，不宣称最终闭包 kernel 验证或端点接入已经完成；后续由 PC 工作继续接 normal birth/step 与联合归纳。
