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
From NutFixed Require Import CSRPortData CSRPortReturnTypes CSRPortDecode.
Module CSRPortReturnNodes.
Module M:=CSRPortReturnTypes.CSRPortReturnTypes.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Lemma enable : chain S.table S.base regs 1 76041%num 76040%num [::23539].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma n78897 : Store.acc 78897%num s=run_binop (Bcomp Beq) 12 2 (Store.acc 78898%num s) (literal 2 [:: false; true]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20381 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78898 snap) in V.
 exact V.
Qed.
Lemma n78896 : Store.acc 78896%num s=run_binop (Bcomp Beq) 7 1 (Store.acc 76037%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20382 ltac:(do 2 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76037 snap) in V.
 exact V.
Qed.
Lemma n78895 : Store.acc 78895%num s=run_binop Band 1 1 (Store.acc 78897%num s) (Store.acc 78896%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20383 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78897 snap) (M.t78896 snap) in V.
 exact V.
Qed.
Lemma n78894 : Store.acc 78894%num s=run_binop (Bcomp Beq) 1 1 (Store.acc 75992%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20384 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t75992 snap) in V.
 exact V.
Qed.
Lemma n78332 : Store.acc 78332%num s=run_binop Band 1 1 (Store.acc 78895%num s) (Store.acc 78894%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20385 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78895 snap) (M.t78894 snap) in V.
 exact V.
Qed.
Lemma n78033 : Store.acc 78033%num s=run_binop Band 1 1 (Store.acc 76041%num s) (Store.acc 78332%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20857 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76041 snap) (M.t78332 snap) in V.
 exact V.
Qed.
Lemma n78902 : Store.acc 78902%num s=run_binop (Bcomp Beq) 12 9 (Store.acc 78898%num s) (literal 9 [:: false; true; false; false; false; false; false; false; true]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20376 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78898 snap) in V.
 exact V.
Qed.
Lemma n78901 : Store.acc 78901%num s=run_binop (Bcomp Beq) 7 1 (Store.acc 76037%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20377 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76037 snap) in V.
 exact V.
Qed.
Lemma n78900 : Store.acc 78900%num s=run_binop Band 1 1 (Store.acc 78902%num s) (Store.acc 78901%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20378 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78902 snap) (M.t78901 snap) in V.
 exact V.
Qed.
Lemma n78899 : Store.acc 78899%num s=run_binop (Bcomp Beq) 1 1 (Store.acc 75992%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20379 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t75992 snap) in V.
 exact V.
Qed.
Lemma n78334 : Store.acc 78334%num s=run_binop Band 1 1 (Store.acc 78900%num s) (Store.acc 78899%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20380 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78900 snap) (M.t78899 snap) in V.
 exact V.
Qed.
Lemma n78131 : Store.acc 78131%num s=run_binop Band 1 1 (Store.acc 76041%num s) (Store.acc 78334%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20859 ltac:(do 12 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76041 snap) (M.t78334 snap) in V.
 exact V.
Qed.
Lemma n78906 : Store.acc 78906%num s=run_binop (Bcomp Beq) 12 10 (Store.acc 78898%num s) (literal 10 [:: false; true; false; false; false; false; false; false; true; true]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20371 ltac:(do 13 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78898 snap) in V.
 exact V.
Qed.
Lemma n78905 : Store.acc 78905%num s=run_binop (Bcomp Beq) 7 1 (Store.acc 76037%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20372 ltac:(do 14 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76037 snap) in V.
 exact V.
Qed.
Lemma n78904 : Store.acc 78904%num s=run_binop Band 1 1 (Store.acc 78906%num s) (Store.acc 78905%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20373 ltac:(do 15 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78906 snap) (M.t78905 snap) in V.
 exact V.
Qed.
Lemma n78903 : Store.acc 78903%num s=run_binop (Bcomp Beq) 1 1 (Store.acc 75992%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20374 ltac:(do 16 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t75992 snap) in V.
 exact V.
Qed.
Lemma n78335 : Store.acc 78335%num s=run_binop Band 1 1 (Store.acc 78904%num s) (Store.acc 78903%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20375 ltac:(do 17 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78904 snap) (M.t78903 snap) in V.
 exact V.
Qed.
Lemma n78233 : Store.acc 78233%num s=run_binop Band 1 1 (Store.acc 76041%num s) (Store.acc 78335%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20861 ltac:(do 18 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76041 snap) (M.t78335 snap) in V.
 exact V.
Qed.
End Snap.
Print Assumptions n78233.
End CSRPortReturnNodes.
