# 已提交49f54ea源码的prepare-only复现审计

真实审计通过，exit0，准备耗时399.25555秒。主源码由`git archive 49f54ea9cf29ce80893b8ea8b37b6c1ec81b73a0`导出到`/home/chensj/nutshell-49f54ea-prepare-y_5hzp3x/source`；没有复制工作区dirty proof。子模块新建local shared/no-hardlinks clone并detached checkout `2ee42d30bcf8ac18f9308cb87d6644168ac2b4da`，起始clean；driver仅在该新clone实际应用已提交的两项语义patch，原工作区submodule未写。

实际运行已提交入口的`--prepare-only`，准备3863份proof源、51份generic源快照及所需27份generic的coqdep拓扑。3863份canonical/prepared SHA均自洽，且全部prepared源码逐项与已验收v123 transformation的after_sha256完全相同，0差异；两项Include修复成功，retained alias为0，拓扑无逆序/缺边。

开始和结束时整个审计目录均无.vo/.vos/.vok/.glob，未启动coqc或coqchk，没有旧build目录作为输入。未发现提交遗漏文件或脚本问题，无需源码修复。当前五个coqchk未杀、未重启。

范围仅为已提交源码的准备阶段真实复现，不代表又完成一次全量编译或kernel。阶段仍81＝8无条件＋73条件，20TLB暂缓，全部101原assert目标未完成。本次不提交或push。

机器报告`committed49f54ea-prepare-only-audit.json`仅保留路径/哈希、计数、拓扑和0差异结果，不复制大transformation。完整source绑定和本地原始证据保留在`/home/chensj/nutshell-49f54ea-prepare-y_5hzp3x`。
