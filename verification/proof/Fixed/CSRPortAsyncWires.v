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
From NutFixed Require Import CSRPortAsyncTypes.
Module CSRPortAsyncWires.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortDecode.CSRPortDecode CSRPortData.CSRPortData CSRPortAsyncTypes.CSRPortAsyncTypes.
Lemma w76000:chain S.table S.base regs 1 76000%num 8375%num [::23577].
Proof. vm_compute;reflexivity. Qed.
Lemma w76001:chain S.table S.base regs 1 76001%num 8376%num [::23576].
Proof. vm_compute;reflexivity. Qed.
Lemma w76002:chain S.table S.base regs 1 76002%num 8377%num [::23575].
Proof. vm_compute;reflexivity. Qed.
Lemma w76003:chain S.table S.base regs 1 76003%num 8378%num [::23574].
Proof. vm_compute;reflexivity. Qed.
Lemma w76004:chain S.table S.base regs 1 76004%num 8379%num [::23573].
Proof. vm_compute;reflexivity. Qed.
Lemma w76005:chain S.table S.base regs 1 76005%num 8380%num [::23572].
Proof. vm_compute;reflexivity. Qed.
Lemma w76006:chain S.table S.base regs 1 76006%num 8381%num [::23571].
Proof. vm_compute;reflexivity. Qed.
Lemma w76007:chain S.table S.base regs 1 76007%num 8382%num [::23570].
Proof. vm_compute;reflexivity. Qed.
Lemma w76008:chain S.table S.base regs 1 76008%num 8383%num [::23569].
Proof. vm_compute;reflexivity. Qed.
Lemma w76009:chain S.table S.base regs 1 76009%num 8384%num [::23568].
Proof. vm_compute;reflexivity. Qed.
Lemma w76010:chain S.table S.base regs 1 76010%num 8385%num [::23567].
Proof. vm_compute;reflexivity. Qed.
Lemma w76011:chain S.table S.base regs 1 76011%num 8386%num [::23566].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Run.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma l76000:size (Store.acc 76000%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76000) fit_uint_low size_low.
Qed.
Lemma l76001:size (Store.acc 76001%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76001) fit_uint_low size_low.
Qed.
Lemma l76002:size (Store.acc 76002%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76002) fit_uint_low size_low.
Qed.
Lemma l76003:size (Store.acc 76003%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76003) fit_uint_low size_low.
Qed.
Lemma l76004:size (Store.acc 76004%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76004) fit_uint_low size_low.
Qed.
Lemma l76005:size (Store.acc 76005%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76005) fit_uint_low size_low.
Qed.
Lemma l76006:size (Store.acc 76006%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76006) fit_uint_low size_low.
Qed.
Lemma l76007:size (Store.acc 76007%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76007) fit_uint_low size_low.
Qed.
Lemma l76008:size (Store.acc 76008%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76008) fit_uint_low size_low.
Qed.
Lemma l76009:size (Store.acc 76009%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76009) fit_uint_low size_low.
Qed.
Lemma l76010:size (Store.acc 76010%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76010) fit_uint_low size_low.
Qed.
Lemma l76011:size (Store.acc 76011%num s) = 1.
Proof.
 by rewrite (path_value snap _ _ _ _ w76011) fit_uint_low size_low.
Qed.
Lemma n78542:Store.acc 78542%num s=run_binop Bcat 6 6 (Store.acc 78544%num s) (Store.acc 78543%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20743 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78544 snap) (t78543 snap) in V. exact V.
Qed.
Lemma n78544:Store.acc 78544%num s=run_binop Bcat 3 3 (Store.acc 78546%num s) (Store.acc 78545%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20742 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78546 snap) (t78545 snap) in V. exact V.
Qed.
Lemma n78546:Store.acc 78546%num s=run_binop Bcat 2 1 (Store.acc 78547%num s) (Store.acc 76002%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20741 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78547 snap) (t76002 snap) in V. exact V.
Qed.
Lemma n78547:Store.acc 78547%num s=run_binop Bcat 1 1 (Store.acc 76000%num s) (Store.acc 76001%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20740 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76000 snap) (t76001 snap) in V. exact V.
Qed.
Lemma n78545:Store.acc 78545%num s=run_binop Bcat 2 1 (Store.acc 78548%num s) (Store.acc 76005%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20739 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78548 snap) (t76005 snap) in V. exact V.
Qed.
Lemma n78548:Store.acc 78548%num s=run_binop Bcat 1 1 (Store.acc 76003%num s) (Store.acc 76004%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20738 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76003 snap) (t76004 snap) in V. exact V.
Qed.
Lemma n78543:Store.acc 78543%num s=run_binop Bcat 3 3 (Store.acc 78550%num s) (Store.acc 78549%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20737 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78550 snap) (t78549 snap) in V. exact V.
Qed.
Lemma n78550:Store.acc 78550%num s=run_binop Bcat 2 1 (Store.acc 78551%num s) (Store.acc 76008%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20736 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78551 snap) (t76008 snap) in V. exact V.
Qed.
Lemma n78551:Store.acc 78551%num s=run_binop Bcat 1 1 (Store.acc 76006%num s) (Store.acc 76007%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20735 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76006 snap) (t76007 snap) in V. exact V.
Qed.
Lemma n78549:Store.acc 78549%num s=run_binop Bcat 2 1 (Store.acc 78552%num s) (Store.acc 76011%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20734 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t78552 snap) (t76011 snap) in V. exact V.
Qed.
Lemma n78552:Store.acc 78552%num s=run_binop Bcat 1 1 (Store.acc 76009%num s) (Store.acc 76010%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (CSRPortAsyncTypes.CSRPortAsyncTypes.member lo_module_0_stmt_20733 ltac:(do 0 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary !value_ref in V. cbn [LoFirrtl.type_of_fexpr] in V.
 rewrite (t76009 snap) (t76010 snap) in V. exact V.
Qed.
End Run.
Print Assumptions n78542.
End CSRPortAsyncWires.
