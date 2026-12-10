# 最终35项条件验收门槛

`verification/scripts/accept-final-normal-net-stage.py` 默认只dry-run，当前实际结果为not_ready：kernel尚未passed/exit0，artifact-audit尚未生成。当前46/101与8条无条件证明未改；未复制验收证据。不会刷新巨型时间/token统计。

只在以下条件全部满足后，显式 `--apply` 才能更新阶段验收：kernel passed/exit0；完整递归且无admit/norec，实际targets精确为最终PC/GPR及memory两模块；artifact-audit passed并绑定当前kernel报告SHA，再独立重核所有source/vo/external；canonical审阅SHA→transform before/after→实际kernel source的5模块绑定全部一致；原生成源码依然仅8行合法proof替换/93原Admitted、kernel模型为精确原定义前缀。

路径不依赖第一条-Q。脚本解析唯一NutProof proof-root，与显式verification_root、transform.output_root及每条unified_source交叉核；library-first命令可通过，任一根漂移、重复或缺失mapping拒绝。

执行命令：

```sh
sh verification/scripts/with-proof-env.sh python3 verification/scripts/accept-final-normal-net-stage.py
# 仅在上行ready且kernel/audit已真实通过后：
sh verification/scripts/with-proof-env.sh python3 verification/scripts/accept-final-normal-net-stage.py --apply
```

成功apply会逐字节保存kernel-validation、artifact-audit、canonical bindings到reports下的`final-pc-gpr-memory-*`，核对复制SHA与起始门槛证据SHA均未变化。随后更新条件端点目录、progress JSON/CSV、remaining-work和逐ID矩阵。先在临时目录验证完整新73条条件目录和81项矩阵，草稿不通过则不动当前计数。

新增原ID仅45、46—76、79、80、82，共35。阶段计数46→81，拆为8无条件+73明确条件；原无条件proved仍8、原Admitted仍93、TLB20继续暂缓。新35与既有46分别保留各自kernel依据，不声称新两target一次kernel重新认证了全部81端点，更不声称全部101原assert目标完成。

7项小验证及临时81矩阵草稿检查见`final35-acceptance-gate-dryrun-validation.json`：临时草稿生成后，5份当前计数文件SHA完全未变。实际pending门槛证据见`final35-acceptance-readiness.json`。这些都是门槛准备和dry-run，不是新增验收。
