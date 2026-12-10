# 81项阶段验收与交付统计快照

当前阶段已验收81/101：8条无条件原证明，加73条明确条件端点。新增35项为PC45、GPR46—76及memory79/80/82。余20条TLB仍暂缓；这不是全部101原assert目标完成，也不是81条无条件原证明。原生成源码仍保留93条Admitted，主文件66308物理行。

最终两模块合并递归kernel已passed/exit0，wall为8368.79445082秒，changed_during_check=[]，7780次artifact hash审计通过。正式kernel、artifact audit、canonical映射已逐字节复制到reports的`final-pc-gpr-memory-*`三份证据。阶段计数只在这些门槛实际通过后更新。

时间快照为2026-12-10T16:02:24.476802+00:00。root线程日历elapsed为549740.48秒（包含等待与空闲）；5964条去重历史job wall合计1470029.52秒，715个记录coqchk run wall合计894641.53秒。并行sum不是总耗时，kernel报告sum与kernel metrics有重叠，不能相加。最终合并kernel耗时以上述8368.79445秒单独列示。

Token快照覆盖32/32个root及后代线程：input=10,604,864,518（其中cached input=10,515,432,448），output=25,304,379，total=10,630,168,897。cache read已在input内、reasoning已在output内，不重复加；cache-write在32线程均显式报告为0。该值是阶段验收后的可重算快照，不是未来所有工作的最终使用量。

另有6个项目内额外Coq进程在统计时仍运行，包含两个并行单target复核、三个辅助复核和旧SP编译；全部未杀或重启。它们未完成的时长尚未进入完成metrics，后续可能增加time/token。主合并kernel通过已作为81项验收依据，额外run仍明确pending。

机器报告：`stage81-proof-time-accounting.json`、`stage81-token-accounting-snapshot.json`。前者记录每条metrics、最终kernel依据、活动额外进程及重算命令；proof目录LOC包含生成bindings和未验收开发源码，不等于手写或已认证proof行数。提交清单仍需在root实际提交前检查SHA，本文不执行提交或push。
