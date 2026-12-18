From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutFixed Require Import EventPortVector EventPortReferenceVector CSRPortData.
From NutFixed Require Import CSRPortDecode.
From NutFixed Require Import CSRPortFaultTypes.
Module CSRPortFaultWiring.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortFaultTypes.CSRPortFaultTypes.
Lemma w76014:chain S.table S.base regs 1 76014%num 8389%num [::23563].
Proof. vm_compute;reflexivity. Qed.
Lemma w76015:chain S.table S.base regs 1 76015%num 8390%num [::23562].
Proof. vm_compute;reflexivity. Qed.
Lemma w76020:chain S.table S.base regs 1 76020%num 8395%num [::23557].
Proof. vm_compute;reflexivity. Qed.
Lemma w76022:chain S.table S.base regs 1 76022%num 76021%num [::23556].
Proof. vm_compute;reflexivity. Qed.
Lemma w76023:chain S.table S.base regs 1 76023%num 8397%num [::23555].
Proof. vm_compute;reflexivity. Qed.
Lemma w76025:chain S.table S.base regs 1 76025%num 76024%num [::23554].
Proof. vm_compute;reflexivity. Qed.
Lemma w76041:chain S.table S.base regs 1 76041%num 76040%num [::23539].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma l76014:size (Store.acc 76014%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76014) fit_uint_low size_low.
Qed.
Lemma l76015:size (Store.acc 76015%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76015) fit_uint_low size_low.
Qed.
Lemma l76020:size (Store.acc 76020%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76020) fit_uint_low size_low.
Qed.
Lemma l76022:size (Store.acc 76022%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76022) fit_uint_low size_low.
Qed.
Lemma l76023:size (Store.acc 76023%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76023) fit_uint_low size_low.
Qed.
Lemma l76025:size (Store.acc 76025%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76025) fit_uint_low size_low.
Qed.
Lemma l76041:size (Store.acc 76041%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76041) fit_uint_low size_low.
Qed.
Lemma l78338:size (Store.acc 78338%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20463 ltac:(do 144 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78338 snap) fit_uint_low size_low.
Qed.
Lemma l78340:size (Store.acc 78340%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20462 ltac:(do 143 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78340 snap) fit_uint_low size_low.
Qed.
Lemma l78342:size (Store.acc 78342%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20420 ltac:(do 0 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78342 snap) fit_uint_low size_low.
Qed.
Lemma l78344:size (Store.acc 78344%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20418 ltac:(do 4 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78344 snap) fit_uint_low size_low.
Qed.
Lemma l78345:size (Store.acc 78345%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20417 ltac:(do 140 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78345 snap) fit_uint_low size_low.
Qed.
Lemma l78416:size (Store.acc 78416%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20786 ltac:(do 2 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78416 snap) fit_uint_low size_low.
Qed.
Lemma l78417:size (Store.acc 78417%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20785 ltac:(do 1 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78417 snap) fit_uint_low size_low.
Qed.
Lemma l78418:size (Store.acc 78418%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20783 ltac:(do 6 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78418 snap) fit_uint_low size_low.
Qed.
Lemma l78419:size (Store.acc 78419%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20782 ltac:(do 5 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78419 snap) fit_uint_low size_low.
Qed.
Lemma l78492:size (Store.acc 78492%num s) = 16.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20805 ltac:(do 137 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78492 snap) fit_uint_low size_low.
Qed.
Lemma l78493:size (Store.acc 78493%num s) = 16.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20790 ltac:(do 122 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78493 snap) fit_uint_low size_low.
Qed.
Lemma l78494:size (Store.acc 78494%num s) = 8.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20797 ltac:(do 136 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78494 snap) fit_uint_low size_low.
Qed.
Lemma l78495:size (Store.acc 78495%num s) = 8.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20804 ltac:(do 129 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78495 snap) fit_uint_low size_low.
Qed.
Lemma l78496:size (Store.acc 78496%num s) = 4.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20800 ltac:(do 128 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78496 snap) fit_uint_low size_low.
Qed.
Lemma l78497:size (Store.acc 78497%num s) = 4.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20803 ltac:(do 125 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78497 snap) fit_uint_low size_low.
Qed.
Lemma l78498:size (Store.acc 78498%num s) = 2.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20801 ltac:(do 124 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78498 snap) fit_uint_low size_low.
Qed.
Lemma l78499:size (Store.acc 78499%num s) = 2.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20802 ltac:(do 123 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78499 snap) fit_uint_low size_low.
Qed.
Lemma l78502:size (Store.acc 78502%num s) = 4.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20793 ltac:(do 135 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78502 snap) fit_uint_low size_low.
Qed.
Lemma l78503:size (Store.acc 78503%num s) = 4.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20796 ltac:(do 132 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78503 snap) fit_uint_low size_low.
Qed.
Lemma l78504:size (Store.acc 78504%num s) = 2.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20794 ltac:(do 131 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78504 snap) fit_uint_low size_low.
Qed.
Lemma l78505:size (Store.acc 78505%num s) = 2.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20795 ltac:(do 130 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78505 snap) fit_uint_low size_low.
Qed.
Lemma l78508:size (Store.acc 78508%num s) = 8.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20774 ltac:(do 121 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78508 snap) fit_uint_low size_low.
Qed.
Lemma l78509:size (Store.acc 78509%num s) = 8.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20789 ltac:(do 31 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78509 snap) fit_uint_low size_low.
Qed.
Lemma l78510:size (Store.acc 78510%num s) = 4.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20781 ltac:(do 30 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78510 snap) fit_uint_low size_low.
Qed.
Lemma l78511:size (Store.acc 78511%num s) = 4.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20788 ltac:(do 8 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78511 snap) fit_uint_low size_low.
Qed.
Lemma l78512:size (Store.acc 78512%num s) = 2.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20784 ltac:(do 7 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78512 snap) fit_uint_low size_low.
Qed.
Lemma l78513:size (Store.acc 78513%num s) = 2.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20787 ltac:(do 3 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78513 snap) fit_uint_low size_low.
Qed.
Lemma l78868:size (Store.acc 78868%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20419 ltac:(do 141 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78868 snap) fit_uint_low size_low.
Qed.
Lemma l78869:size (Store.acc 78869%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20416 ltac:(do 139 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78869 snap) fit_uint_low size_low.
Qed.
Lemma n78417:Store.acc 78417%num s=C.fit (Fuint 1) (Store.acc 78342%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20785 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78342 snap) in V. exact V.
Qed.
Lemma n78513:Store.acc 78513%num s=run_binop Bcat 1 1 (Store.acc 78417%num s) (Store.acc 78416%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20787 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78417 snap) (t78416 snap) in V. exact V.
Qed.
Lemma n78419:Store.acc 78419%num s=C.fit (Fuint 1) (Store.acc 78344%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20782 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78344 snap) in V. exact V.
Qed.
Lemma n78512:Store.acc 78512%num s=run_binop Bcat 1 1 (Store.acc 78419%num s) (Store.acc 78418%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20784 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78419 snap) (t78418 snap) in V. exact V.
Qed.
Lemma n78511:Store.acc 78511%num s=run_binop Bcat 2 2 (Store.acc 78513%num s) (Store.acc 78512%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20788 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78513 snap) (t78512 snap) in V. exact V.
Qed.
Lemma n78509:Store.acc 78509%num s=run_binop Bcat 4 4 (Store.acc 78511%num s) (Store.acc 78510%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20789 ltac:(do 31 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78511 snap) (t78510 snap) in V. exact V.
Qed.
Lemma n78493:Store.acc 78493%num s=run_binop Bcat 8 8 (Store.acc 78509%num s) (Store.acc 78508%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20790 ltac:(do 122 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78509 snap) (t78508 snap) in V. exact V.
Qed.
Lemma n78498:Store.acc 78498%num s=run_binop Bcat 1 1 (Store.acc 76014%num s) (Store.acc 76015%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20801 ltac:(do 124 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76014 snap) (t76015 snap) in V. exact V.
Qed.
Lemma n78497:Store.acc 78497%num s=run_binop Bcat 2 2 (Store.acc 78499%num s) (Store.acc 78498%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20803 ltac:(do 125 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78499 snap) (t78498 snap) in V. exact V.
Qed.
Lemma n78495:Store.acc 78495%num s=run_binop Bcat 4 4 (Store.acc 78497%num s) (Store.acc 78496%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20804 ltac:(do 129 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78497 snap) (t78496 snap) in V. exact V.
Qed.
Lemma n78505:Store.acc 78505%num s=run_binop Bcat 1 1 (Store.acc 76020%num s) (Store.acc 76022%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20795 ltac:(do 130 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76020 snap) (t76022 snap) in V. exact V.
Qed.
Lemma n78504:Store.acc 78504%num s=run_binop Bcat 1 1 (Store.acc 76023%num s) (Store.acc 76025%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20794 ltac:(do 131 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76023 snap) (t76025 snap) in V. exact V.
Qed.
Lemma n78503:Store.acc 78503%num s=run_binop Bcat 2 2 (Store.acc 78505%num s) (Store.acc 78504%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20796 ltac:(do 132 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78505 snap) (t78504 snap) in V. exact V.
Qed.
Lemma n78494:Store.acc 78494%num s=run_binop Bcat 4 4 (Store.acc 78503%num s) (Store.acc 78502%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20797 ltac:(do 136 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78503 snap) (t78502 snap) in V. exact V.
Qed.
Lemma n78492:Store.acc 78492%num s=run_binop Bcat 8 8 (Store.acc 78495%num s) (Store.acc 78494%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20805 ltac:(do 137 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78495 snap) (t78494 snap) in V. exact V.
Qed.
Lemma n78466:Store.acc 78466%num s=run_binop Bor 16 16 (Store.acc 78493%num s) (Store.acc 78492%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20806 ltac:(do 138 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78493 snap) (t78492 snap) in V. exact V.
Qed.
Lemma n78340:Store.acc 78340%num s=C.fit (Fuint 1) (Store.acc 76025%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20462 ltac:(do 143 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76025 snap) in V. exact V.
Qed.
Lemma n78338:Store.acc 78338%num s=C.fit (Fuint 1) (Store.acc 76022%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20463 ltac:(do 144 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76022 snap) in V. exact V.
Qed.
Lemma n78869:Store.acc 78869%num s=run_binop Band 1 1 (Store.acc 76015%num s) (Store.acc 76041%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20416 ltac:(do 139 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76015 snap) (t76041 snap) in V. exact V.
Qed.
Lemma n78345:Store.acc 78345%num s=C.fit (Fuint 1) (Store.acc 78869%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20417 ltac:(do 140 right;by left))) Logic.eq_refl.
 rewrite value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78869 snap) in V. exact V.
Qed.
Lemma n78868:Store.acc 78868%num s=run_binop Bor 1 1 (Store.acc 78345%num s) (Store.acc 78344%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20419 ltac:(do 141 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78345 snap) (t78344 snap) in V. exact V.
Qed.
Lemma n78833:Store.acc 78833%num s=run_binop Bor 1 1 (Store.acc 78868%num s) (Store.acc 78342%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20421 ltac:(do 142 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78868 snap) (t78342 snap) in V. exact V.
Qed.
Lemma n78813:Store.acc 78813%num s=run_binop Bor 1 1 (Store.acc 78340%num s) (Store.acc 78338%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20464 ltac:(do 145 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78340 snap) (t78338 snap) in V. exact V.
Qed.
End Run.
Print Assumptions n78466.
End CSRPortFaultWiring.
