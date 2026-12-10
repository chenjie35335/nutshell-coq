# IM normal 净后继条件端点：正式阶段报告（2026-12-11）

本轮在实际 flattened low FIRRTL 的成功 `generated_lo_run` 上，完成PC/RF同执行联合归纳及PC45、GPR46—76、memory79/80/82的35条原断言条件端点。最终统一根v123的两个总端点已通过完整递归Coq kernel检查及artifact/source绑定审计，readiness已实际应用为 `accepted`。阶段验收现为 **81/101＝8条无条件＋73条条件**；其余20条TLB暂缓。35条新验收均为明确 `supported_run` 下的条件端点，没有把对应原无条件Lemma升级为无条件证明，也不表示所有IM执行无条件正确。

PC/GPR部分具体32个原ID为：45、46、47、48、49、50、51、52、53、54、55、56、57、58、59、60、61、62、63、64、65、66、67、68、69、70、71、72、73、74、75、76。GPR descriptor 行逐项对应46—76；x0的77不重复计入。另3个新验收原ID为79、80、82。辅助lemma与联合归纳不另算原assert。

## 条件的实际含义

- **原观察相位与 enable 保持不变。** 端点调用完整原PC/GPR谓词，不把比较改成低位比较，也不以人为关闭guard完成证明。PC格式条件只在原PC45的实际有效且非reset观察使能处施加。
- **normal 净后继边界。** 历史实际退休事件确定父owner及其真实capture；该次退休的redirect信号必须为零。父capture之后的第一child由真实LoadQueue连接、无取消/无中间capture的safe span及实际child capture确定；只有这个child真实被checker观察时，才要求其raw PC等于历史退休raw信号算出的normalized successor（比较低39位）。这不是逐个中间fetch地址相等条件：未观察、取消路径和中间误差补偿仍未被逐点约束。redirect退休走已证明的redirect分支，不落入此normal raw条件。新条件比旧全retire量化边界更宽松，已有旧边界蕴含新边界的定理；不声称已证明它在所有可能表述中最弱。
- **NoRedirect是内部保存的历史事实。** 新normal receipt origin把它与同一实际退休witness绑定，normal step在真实退休处保存，quiet/capture/payload传播；它不是额外假设一个参考PC相等、全程RF相等或联合Infrastructure。
- **DIV精确不匹配边界。** 在实际非reset、有效DIV且目的寄存器非x0的提交观察，排除64位操作数对 `(+2^31, -1)`。当前参考实现对该对返回 `+2^31`，ISA有符号DIV返回 `-2^31`；这不是通常的 `(-2^63, -1)` 溢出对，也不是禁用所有DIV。该边界不约束bubble或x0目的写回，未把局部不匹配定理冒充已构造的可达反例。
- **PC仍比较完整64位。** 低39位后继证明配合观察处的格式条件 `low64(referencePC) = sign_extend39(low39(referencePC))`，恢复完整原PC比较；没有把原64位assert弱化为仅39位相等。
- **初始化与reset。** 沿用真实formal Initial求值及生成assumptions；startup约束实际执行Cycle 0的top reset输入为高，此后每个实际执行cycle为低。Cycle 0与独立formal Initial相位不能混同。本轮不覆盖任意时刻再次reset的协议。

## IM/M与memory范围

输入域在真实frontend valid且非reset时检查32位指令字，即使当时not ready也受约束；不是仅fire时约束。71个实际mask行表示65条本阶段RV64IM指令，包含全部13条M指令及ECALL/EBREAK（另6行是shift替代解码）。指令域本身不加入rd/rs1、操作数、对齐或结果限制；上述DIV、PC格式及无异常域仍是独立条件。ECALL/EBREAK字面编码在域内，不等于本轮已证明其trap语义；实际有效异常与外部中断仍受既定无异常域约束。

memory最终净端点另覆盖原79、80、82，复用同一执行的联合基础设施；它还保留实际原观察处的store payload兼容、store虚拟地址signed39 canonical及ordinary load虚拟地址signed39 canonical条件。不能由PC/GPR这32条的结果推断任意memory配置或所有memory行为无条件正确。

本阶段没有C或Zicsr软件指令验收，也没有新增TLB验收；无异常域的CSR guard排除不等于CSR指令语义正确性。此前独立CSR/event断言证据的范围不得扩写成本轮支持这些指令。暂缓的TLB原断言仍是未完成范围。

## 正式验收证据与提交状态

最终总端点为 `OriginalPCAndGPRNormalNetConditional.generated_original_assertions` 与 `IMMemoryNormalNetRunEndpoints.generated_assertions`；两者本地 `Print Assumptions` 均为 `Closed under the global context`。正式证据如下：

- [统一递归kernel报告](final-pc-gpr-memory-kernel-validation.json)：`status=passed`、`exit_code=0`，耗时8368.79445秒；Coq 8.20.1；递归检查包括Require-only依赖及外部导入，无 `admit` 或 `norec`，检查期间无artifact改变。
- [kernel artifact审计](final-pc-gpr-memory-kernel-artifact-audit.json)：`status=passed`，7780次hash核验通过，绑定最终kernel报告。该审计自身不自动改变原断言计数。
- [canonical源码绑定](final-pc-gpr-memory-canonical-bindings.json)：`status=passed`，连接已审阅canonical源码、统一根转换前后hash和实际受kernel检查的源。
- [阶段验收readiness](final35-acceptance-readiness.json)：`status=accepted`、`dry_run=false`、`failures=[]`、`counts_modified=true`；35个条件原ID已应用，记录最终81＝8＋73及20条TLB暂缓。

阶段计数和未验收原ID还可复核 [原断言计数审计](final-stage-assertion-count-audit-zh.md)。历史 [交付草稿](im-normal-net-stage-delivery-draft-zh.md) 保留其当时的kernel待验状态，不覆盖本正式报告。

本报告未修改proof或扩大条件域。报告提交及向远端 `nut-proof` 的最终push仍待root完成。
