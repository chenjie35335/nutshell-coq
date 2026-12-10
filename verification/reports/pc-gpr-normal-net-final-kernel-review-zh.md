# 最终 PC/GPR kernel 验证准备

仅准备脚本与清单，尚未启动递归 kernel，也未对未完成统一根生成闭包。真实 target 是 `NutProof.OriginalPCAndGPRNormalNetConditional` 的 `generated_original_assertions`：输入真实 `generated_lo_run`、原 `lo_assumptions_along` 和显式 supported_run，结论为原 PC45 与 GPR46—76 的原 checker 谓词。只核验 helper 或 joint record 不足以验收。

旧 stage46 报告覆盖 8 个无条件原断言及 38 个条件端点，共 18 个模块 target；其递归 coqchk 已通过，但不覆盖新联合 PC/GPR 端点。该次耗时约 3719 秒、峰值 RSS 27.2GB，宜在正式统一根完成后只运行一次新完整闭包，不并行复制超大 kernel。仍保留 75% 主机内存限制及 /home/chensj 工具链。

正式统一 `verification` 根准备好后，先运行（替换尖括号路径）：

```sh
sh verification/scripts/with-proof-env.sh python3 verification/scripts/prepare-pc-gpr-normal-net-kernel.py --verification-root <FINAL_UNIFIED_VERIFICATION_ROOT> --transformation-report <FINAL_PASSED_TRANSFORMATION_REPORT> --output-dir verification/build/pc-gpr-normal-net-final-kernel
```

该命令只生成可 review 的 `closure-manifest.json`，核对真实端点源码的 generated signature、完整递归 coqdep source/vo 哈希及新边界在闭包中。完整审阅后，在同一命令末尾增加 `--run-kernel`。它重新产生 kernel run 自己的 hash manifest，执行默认递归 `coqchk -silent -bytecode-compiler yes -o`，无 `-norec`/`-admit`，经 proof-memory-budget.py 管理；成功后自动运行 audit-kernel-artifacts.py 复核全部记录哈希。外部 imports 同样由递归 coqchk 验证。不得把 manifest-only 结果记为 kernel passed。

必查闭包包括新 normal retirement origin、normal successor frontier、guarded observed net boundary、normal joint execution/infrastructure，以及两个原 PC/GPR assembly。新 raw 只能在历史 retired NoRedirect 条件下要求净后继相等；old_boundary_sufficient、normal_head 与 provenance transport 需随闭包验收。旧 raw 出现在闭包中可由单向兼容引理的 import 引起，不等于旧 raw 被安装为最终前提；最终 supported_run 必须引用新模块。

`check-generated.py` 已有原行替换检查，但其 splitlines 忽略换行差异。新 `check-generated-proof-lines-exact.py` 对除准许的原 Admitted 行外逐行比较原始字节，且仅接受 `Proof. exact QualifiedName. Qed.` 单行替换；原 Lemma、谓词/assumption、节点定义和模型前缀必须不变。本轮检查通过：8 行既有合法替换、93 个原 Admitted 保留。负向检查确认节点文字修改、换行修改、任意 tactic 替换均拒绝。条件 supported_run 定理不授权把原无条件 PC/GPR Admitted 行改成该条件定理。

最终汇报还需检查实际生成端点 `Print Assumptions` 与最终 source identities、artifact audit passed、运行期无哈希漂移；条件端点通过后才能更新 stage acceptance，不能增加无条件原断言完成数。具体 review 计划见 `pc-gpr-normal-net-final-kernel-plan.json`。

## 同次验证 memory79/80/82

frontend 的最终真实 generated memory 端点为 `NutProof.IMMemoryNormalNetRunEndpoints.generated_assertions`。在上面的 review 命令加 `--include-memory`，脚本把该模块作为可选第二 target；与 PC/GPR 使用同一个统一根、同一个递归 coqchk 进程，共享闭包检查，不分别重复大规模验证。默认仍为 manifest-only，执行 kernel 仍需 `--run-kernel`。脚本核验新 memory generated signature、三条原谓词、最终 observation_conditions，以及五个 memory 桥接模块在闭包中。

79 的格式 mismatch 出处为 stage-mismatch-register.json 的 Narrow store full bus 条目；最新局部精确格式边界证据是 `ucvt-fixed-im-store-data-minimum-v4-kernel-validation.json` 与对应 root-audit。DUT narrow store 重复低 payload，reference 零扩展；在已证同 owner formatter 上，SB/SH/SW 全64位一致 iff payload 的低8/16/32为零，SD 任意，窄写的源高位任意。该结果是原全bus比较的限制，不声称 ISA masked store 的数据效果错误。

80/82 的虚拟39位截断后 signextend64 与 reference 64位/翻译地址之间的表示问题，历史出处是 `memory-address-width-candidate.md`；旧 `memory-store-address-scope.md` 和 `memory-load-address-scope.md` 记录早期受限端点，含已过时 MixedV4/SD-only/LD-only/VM-off 局部条件。最终中文说明应以新 `IMMemoryGeneratedExecutionEndpoints.observation_conditions` 与 `IMNoExceptionMemoryObservationBoundary.observation_condition` 为准：仅在最终实际 enabled 原比较时检查79 payload、80/82 canonical39，不给所有前缀地址施加限制；RF、queue/owner及joint infrastructure 由内部定理提供。没有在本次准备中构造或认证完整可达反例，也没有证明地址条件绝对最弱。

## Canonical 与 alias-free 源绑定

正式统一根会展开Module别名，其源码SHA通常不同于已审阅canonical SHA。脚本现支持 `--transformation-report`：每个已审边界与两个最终端点均要求canonical当前源码SHA等于review SHA，转换报告对应row.before_sha256也等于该SHA，而统一根实际文件SHA必须等于row.after_sha256。结果写入 `reviewed-source-bindings.json`，包含转换报告及静态审阅报告SHA。未给转换报告时仅接受与canonical逐字相同的根，不允许绕过检查。

别名展开也会改变 `B.original_assert`/`G.observation_conditions` 等拼写，因此签名检查在被上述双向SHA链绑定的canonical源上完成，实际kernel仍使用统一expanded源。最终端点不再跳过review SHA；若canonical端点发生新修复，必须先刷新静态review。

小规模mapping验证通过：v115正式根的三个真实alias-expanded模块满足before/after绑定；合成端点绑定通过；缺报告、错误before SHA、expanded源码漂移、canonical源码漂移均正确拒绝。证据为 `final-kernel-source-transformation-mapping-audit.json`。本验证没有启动kernel或大依赖闭包。

## 复用已完成闭包清单

`check-kernel-closure.py --reuse-manifest <已完成manifest.json>` 跳过重复coqdep遍历，但先重新核验所有source、vo和external哈希，以及完整targets/namespace-root command、compiler和recursive/admit/norec标记。只接受已完成的manifest_only；running、根映射不同或任一文件漂移均拒绝。新kernel报告另写，记录原manifest SHA和预检查次数；正常经memory gate运行完整递归coqchk，结束再次查哈希。旧格式没有verification_root时，只能由与当前命令完全相同的全部namespace-root映射推导，不能重新绑定到另一个冻结根。

wrapper的第一次 `--run-kernel` 自动复用刚生成的closure-manifest，无第二次walk。如果此前已经生成清单，再运行wrapper时加：

```sh
--reuse-manifest verification/build/pc-gpr-normal-net-final-kernel/closure-manifest.json --run-kernel
```

该选项同样保留canonical/expanded源绑定和最终artifact audit。15项小规模验证见 `kernel-manifest-reuse-small-validation.json`；它不包含任何大kernel执行结果。
