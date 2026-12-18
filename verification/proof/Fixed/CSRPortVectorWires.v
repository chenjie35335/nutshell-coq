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
Module CSRPortVectorWires.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortFaultTypes.CSRPortFaultTypes.
Lemma w76012:chain S.table S.base regs 1 76012%num 8387%num [::23565].
Proof. vm_compute;reflexivity. Qed.
Lemma w76013:chain S.table S.base regs 1 76013%num 8388%num [::23564].
Proof. vm_compute;reflexivity. Qed.
Lemma w76014:chain S.table S.base regs 1 76014%num 8389%num [::23563].
Proof. vm_compute;reflexivity. Qed.
Lemma w76015:chain S.table S.base regs 1 76015%num 8390%num [::23562].
Proof. vm_compute;reflexivity. Qed.
Lemma w76016:chain S.table S.base regs 1 76016%num 8391%num [::23561].
Proof. vm_compute;reflexivity. Qed.
Lemma w76017:chain S.table S.base regs 1 76017%num 8392%num [::23560].
Proof. vm_compute;reflexivity. Qed.
Lemma w76018:chain S.table S.base regs 1 76018%num 8393%num [::23559].
Proof. vm_compute;reflexivity. Qed.
Lemma w76019:chain S.table S.base regs 1 76019%num 8394%num [::23558].
Proof. vm_compute;reflexivity. Qed.
Lemma w76020:chain S.table S.base regs 1 76020%num 8395%num [::23557].
Proof. vm_compute;reflexivity. Qed.
Lemma w76022:chain S.table S.base regs 1 76022%num 76021%num [::23556].
Proof. vm_compute;reflexivity. Qed.
Lemma w76023:chain S.table S.base regs 1 76023%num 8397%num [::23555].
Proof. vm_compute;reflexivity. Qed.
Lemma w76025:chain S.table S.base regs 1 76025%num 76024%num [::23554].
Proof. vm_compute;reflexivity. Qed.
Lemma w76026:chain S.table S.base regs 1 76026%num 8399%num [::23553].
Proof. vm_compute;reflexivity. Qed.
Lemma w76027:chain S.table S.base regs 1 76027%num 8400%num [::23552].
Proof. vm_compute;reflexivity. Qed.
Lemma w76028:chain S.table S.base regs 1 76028%num 8401%num [::23551].
Proof. vm_compute;reflexivity. Qed.
Lemma w76029:chain S.table S.base regs 1 76029%num 8402%num [::23550].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma l76012:size (Store.acc 76012%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76012) fit_uint_low size_low.
Qed.
Lemma l76013:size (Store.acc 76013%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76013) fit_uint_low size_low.
Qed.
Lemma l76014:size (Store.acc 76014%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76014) fit_uint_low size_low.
Qed.
Lemma l76015:size (Store.acc 76015%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76015) fit_uint_low size_low.
Qed.
Lemma l76016:size (Store.acc 76016%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76016) fit_uint_low size_low.
Qed.
Lemma l76017:size (Store.acc 76017%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76017) fit_uint_low size_low.
Qed.
Lemma l76018:size (Store.acc 76018%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76018) fit_uint_low size_low.
Qed.
Lemma l76019:size (Store.acc 76019%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76019) fit_uint_low size_low.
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
Lemma l76026:size (Store.acc 76026%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76026) fit_uint_low size_low.
Qed.
Lemma l76027:size (Store.acc 76027%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76027) fit_uint_low size_low.
Qed.
Lemma l76028:size (Store.acc 76028%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76028) fit_uint_low size_low.
Qed.
Lemma l76029:size (Store.acc 76029%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76029) fit_uint_low size_low.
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
Lemma l78422:size (Store.acc 78422%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20779 ltac:(do 19 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78422 snap) fit_uint_low size_low.
Qed.
Lemma l78423:size (Store.acc 78423%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20778 ltac:(do 18 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78423 snap) fit_uint_low size_low.
Qed.
Lemma l78424:size (Store.acc 78424%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20776 ltac:(do 28 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78424 snap) fit_uint_low size_low.
Qed.
Lemma l78425:size (Store.acc 78425%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20775 ltac:(do 24 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78425 snap) fit_uint_low size_low.
Qed.
Lemma l78430:size (Store.acc 78430%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20771 ltac:(do 33 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78430 snap) fit_uint_low size_low.
Qed.
Lemma l78431:size (Store.acc 78431%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20770 ltac:(do 32 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78431 snap) fit_uint_low size_low.
Qed.
Lemma l78432:size (Store.acc 78432%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20768 ltac:(do 36 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78432 snap) fit_uint_low size_low.
Qed.
Lemma l78433:size (Store.acc 78433%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20767 ltac:(do 35 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78433 snap) fit_uint_low size_low.
Qed.
Lemma l78436:size (Store.acc 78436%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20764 ltac:(do 115 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78436 snap) fit_uint_low size_low.
Qed.
Lemma l78437:size (Store.acc 78437%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20763 ltac:(do 45 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78437 snap) fit_uint_low size_low.
Qed.
Lemma l78438:size (Store.acc 78438%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20761 ltac:(do 118 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78438 snap) fit_uint_low size_low.
Qed.
Lemma l78439:size (Store.acc 78439%num s) = 1.
Proof.
 have [T V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20760 ltac:(do 117 right;by left))) Logic.eq_refl.
 by rewrite V -T (t78439 snap) fit_uint_low size_low.
Qed.
Lemma n78493:Store.acc 78493%num s=run_binop Bcat 8 8 (Store.acc 78509%num s) (Store.acc 78508%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20790 ltac:(do 122 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78509 snap) (t78508 snap) in V. exact V.
Qed.
Lemma n78509:Store.acc 78509%num s=run_binop Bcat 4 4 (Store.acc 78511%num s) (Store.acc 78510%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20789 ltac:(do 31 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78511 snap) (t78510 snap) in V. exact V.
Qed.
Lemma n78511:Store.acc 78511%num s=run_binop Bcat 2 2 (Store.acc 78513%num s) (Store.acc 78512%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20788 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78513 snap) (t78512 snap) in V. exact V.
Qed.
Lemma n78513:Store.acc 78513%num s=run_binop Bcat 1 1 (Store.acc 78417%num s) (Store.acc 78416%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20787 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78417 snap) (t78416 snap) in V. exact V.
Qed.
Lemma n78512:Store.acc 78512%num s=run_binop Bcat 1 1 (Store.acc 78419%num s) (Store.acc 78418%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20784 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78419 snap) (t78418 snap) in V. exact V.
Qed.
Lemma n78510:Store.acc 78510%num s=run_binop Bcat 2 2 (Store.acc 78515%num s) (Store.acc 78514%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20781 ltac:(do 30 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78515 snap) (t78514 snap) in V. exact V.
Qed.
Lemma n78515:Store.acc 78515%num s=run_binop Bcat 1 1 (Store.acc 78423%num s) (Store.acc 78422%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20780 ltac:(do 20 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78423 snap) (t78422 snap) in V. exact V.
Qed.
Lemma n78514:Store.acc 78514%num s=run_binop Bcat 1 1 (Store.acc 78425%num s) (Store.acc 78424%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20777 ltac:(do 29 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78425 snap) (t78424 snap) in V. exact V.
Qed.
Lemma n78508:Store.acc 78508%num s=run_binop Bcat 4 4 (Store.acc 78520%num s) (Store.acc 78519%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20774 ltac:(do 121 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78520 snap) (t78519 snap) in V. exact V.
Qed.
Lemma n78520:Store.acc 78520%num s=run_binop Bcat 2 2 (Store.acc 78522%num s) (Store.acc 78521%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20773 ltac:(do 38 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78522 snap) (t78521 snap) in V. exact V.
Qed.
Lemma n78522:Store.acc 78522%num s=run_binop Bcat 1 1 (Store.acc 78431%num s) (Store.acc 78430%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20772 ltac:(do 34 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78431 snap) (t78430 snap) in V. exact V.
Qed.
Lemma n78521:Store.acc 78521%num s=run_binop Bcat 1 1 (Store.acc 78433%num s) (Store.acc 78432%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20769 ltac:(do 37 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78433 snap) (t78432 snap) in V. exact V.
Qed.
Lemma n78519:Store.acc 78519%num s=run_binop Bcat 2 2 (Store.acc 78524%num s) (Store.acc 78523%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20766 ltac:(do 120 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78524 snap) (t78523 snap) in V. exact V.
Qed.
Lemma n78524:Store.acc 78524%num s=run_binop Bcat 1 1 (Store.acc 78437%num s) (Store.acc 78436%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20765 ltac:(do 116 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78437 snap) (t78436 snap) in V. exact V.
Qed.
Lemma n78523:Store.acc 78523%num s=run_binop Bcat 1 1 (Store.acc 78439%num s) (Store.acc 78438%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20762 ltac:(do 119 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78439 snap) (t78438 snap) in V. exact V.
Qed.
Lemma n78492:Store.acc 78492%num s=run_binop Bcat 8 8 (Store.acc 78495%num s) (Store.acc 78494%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20805 ltac:(do 137 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78495 snap) (t78494 snap) in V. exact V.
Qed.
Lemma n78495:Store.acc 78495%num s=run_binop Bcat 4 4 (Store.acc 78497%num s) (Store.acc 78496%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20804 ltac:(do 129 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78497 snap) (t78496 snap) in V. exact V.
Qed.
Lemma n78497:Store.acc 78497%num s=run_binop Bcat 2 2 (Store.acc 78499%num s) (Store.acc 78498%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20803 ltac:(do 125 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78499 snap) (t78498 snap) in V. exact V.
Qed.
Lemma n78499:Store.acc 78499%num s=run_binop Bcat 1 1 (Store.acc 76012%num s) (Store.acc 76013%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20802 ltac:(do 123 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76012 snap) (t76013 snap) in V. exact V.
Qed.
Lemma n78498:Store.acc 78498%num s=run_binop Bcat 1 1 (Store.acc 76014%num s) (Store.acc 76015%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20801 ltac:(do 124 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76014 snap) (t76015 snap) in V. exact V.
Qed.
Lemma n78496:Store.acc 78496%num s=run_binop Bcat 2 2 (Store.acc 78501%num s) (Store.acc 78500%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20800 ltac:(do 128 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78501 snap) (t78500 snap) in V. exact V.
Qed.
Lemma n78501:Store.acc 78501%num s=run_binop Bcat 1 1 (Store.acc 76016%num s) (Store.acc 76017%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20799 ltac:(do 126 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76016 snap) (t76017 snap) in V. exact V.
Qed.
Lemma n78500:Store.acc 78500%num s=run_binop Bcat 1 1 (Store.acc 76018%num s) (Store.acc 76019%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20798 ltac:(do 127 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76018 snap) (t76019 snap) in V. exact V.
Qed.
Lemma n78494:Store.acc 78494%num s=run_binop Bcat 4 4 (Store.acc 78503%num s) (Store.acc 78502%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20797 ltac:(do 136 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78503 snap) (t78502 snap) in V. exact V.
Qed.
Lemma n78503:Store.acc 78503%num s=run_binop Bcat 2 2 (Store.acc 78505%num s) (Store.acc 78504%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20796 ltac:(do 132 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78505 snap) (t78504 snap) in V. exact V.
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
Lemma n78502:Store.acc 78502%num s=run_binop Bcat 2 2 (Store.acc 78507%num s) (Store.acc 78506%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20793 ltac:(do 135 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78507 snap) (t78506 snap) in V. exact V.
Qed.
Lemma n78507:Store.acc 78507%num s=run_binop Bcat 1 1 (Store.acc 76026%num s) (Store.acc 76027%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20792 ltac:(do 133 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76026 snap) (t76027 snap) in V. exact V.
Qed.
Lemma n78506:Store.acc 78506%num s=run_binop Bcat 1 1 (Store.acc 76028%num s) (Store.acc 76029%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortFaultTypes.CSRPortFaultTypes.member lo_module_0_stmt_20791 ltac:(do 134 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76028 snap) (t76029 snap) in V. exact V.
Qed.
End Run.
Print Assumptions n78493.
End CSRPortVectorWires.
