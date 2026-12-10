# 原断言 ID 与阶段验收计数审计

从实际 `NutCore.v` 原 Lemma 清单读取，共101条：ID为0—99及101。没有 ID100；不能因最高编号101就算成102条。逐ID机器矩阵为 `final-stage-assertion-acceptance-matrix.json`，重建命令为 `sh verification/scripts/with-proof-env.sh python3 verification/scripts/prepare-stage-assertion-matrix.py`。

当前计数保持不变：8条无条件原断言（40、41、42、43、77、94、98、99），加38条已有条件验收，共46/101。实际 generated 源仍保留93条 Admitted。条件验收不等于修改原无条件 Lemma。

|组|原总数|当前无条件|当前阶段验收|本轮待验收|
|---|---:|---:|---:|---:|
|CSR11—44|34|4|34|0|
|Events6—10|5|0|5|0|
|GPR46—77|32|1|1|31|
|PC45|1|0|0|1|
|Memory78—82|5|0|2|3|
|TLB0—5、83—97|21|1|1|0（20暂缓）|
|Structural98—99|2|2|2|0|
|IBF101|1|0|1|0|

PC45和GPR46—76共32项，加memory79/80/82共3项，只有在真实 generated 最终条件端点完成统一根递归 kernel 与 artifact audit，并获阶段验收后，才能把阶段计数从46增至81。届时是8无条件加73条件，仍不是81条无条件原证明。

余下20条TLB为0—5、83—93、95—97。用户最初“所有assert”目标包含这些原断言；本阶段IM下暂缓TLB不代表该目标已完成。即使81项阶段验收，也仍有20项未验收。

历史 `assertion-progress-report-current.json` 的 `groups.proved` 数的是无条件8条；`stage_acceptance.accepted` 数的是8+38=46，两种口径不可混加。某些历史“scope”文档中的“只有8条完成”也指无条件口径，不能据此覆盖当前阶段条件验收记录。

机器矩阵为每个ID保存原 enable、原comparison、完整all_instances wrapper、原valid statement及当前proof body；38个既有条件端点都再次核对源码直接包含对应完整原谓词名。新GPR Forall descriptor rows精确覆盖46—76，未把x0/77重复计入新32项。矩阵保留每项条件profile、已有kernel出处与待验收标记；新端点profile记录supported_run原声明及源码SHA。不会把辅助lemma计成额外原assert，也不自动推进任何完成状态。
