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
From NutFixed Require Import CSRPortData CSRPortSystemTypes CSRPortDecode.
Module CSRPortSystemNodes.
Module M:=CSRPortSystemTypes.CSRPortSystemTypes.
Import CheckerRows.CheckerRows ParameterizedRFTransitionCone.ParameterizedRFTransitionCone
 CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode.
Lemma enable : chain S.table S.base regs 1 76041%num 76040%num [::23539].
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma n78540 : Store.acc 78540%num s=run_binop (Bcomp Beq) 2 2 (Store.acc 76658%num s) (literal 2 [:: true; true]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20746 ltac:(do 0 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76658 snap) in V.
 exact V.
Qed.
Lemma n78539 : Store.acc 78539%num s=run_binop Band 1 1 (Store.acc 78540%num s) (Store.acc 76041%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20747 ltac:(do 1 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78540 snap) (M.t76041 snap) in V.
 exact V.
Qed.
Lemma n78910 : Store.acc 78910%num s=run_binop (Bcomp Beq) 12 1 (Store.acc 78898%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20366 ltac:(do 3 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78898 snap) in V.
 exact V.
Qed.
Lemma n78909 : Store.acc 78909%num s=run_binop (Bcomp Beq) 7 1 (Store.acc 76037%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20367 ltac:(do 4 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76037 snap) in V.
 exact V.
Qed.
Lemma n78908 : Store.acc 78908%num s=run_binop Band 1 1 (Store.acc 78910%num s) (Store.acc 78909%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20368 ltac:(do 5 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78910 snap) (M.t78909 snap) in V.
 exact V.
Qed.
Lemma n78907 : Store.acc 78907%num s=run_binop (Bcomp Beq) 1 1 (Store.acc 75992%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20369 ltac:(do 6 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t75992 snap) in V.
 exact V.
Qed.
Lemma n78534 : Store.acc 78534%num s=run_binop Band 1 1 (Store.acc 78908%num s) (Store.acc 78907%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20370 ltac:(do 7 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78908 snap) (M.t78907 snap) in V.
 exact V.
Qed.
Lemma n78516 : Store.acc 78516%num s=run_binop Band 1 1 (Store.acc 78539%num s) (Store.acc 78534%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20748 ltac:(do 8 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78539 snap) (M.t78534 snap) in V.
 exact V.
Qed.
Lemma n78536 : Store.acc 78536%num s=run_binop (Bcomp Beq) 2 1 (Store.acc 76658%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20752 ltac:(do 9 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76658 snap) in V.
 exact V.
Qed.
Lemma n78535 : Store.acc 78535%num s=run_binop Band 1 1 (Store.acc 78536%num s) (Store.acc 76041%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20753 ltac:(do 10 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78536 snap) (M.t76041 snap) in V.
 exact V.
Qed.
Lemma n78517 : Store.acc 78517%num s=run_binop Band 1 1 (Store.acc 78535%num s) (Store.acc 78534%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20754 ltac:(do 11 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78535 snap) (M.t78534 snap) in V.
 exact V.
Qed.
Lemma n78538 : Store.acc 78538%num s=run_binop (Bcomp Beq) 2 1 (Store.acc 76658%num s) (literal 1 [:: true]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20749 ltac:(do 12 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76658 snap) in V.
 exact V.
Qed.
Lemma n78537 : Store.acc 78537%num s=run_binop Band 1 1 (Store.acc 78538%num s) (Store.acc 76041%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20750 ltac:(do 13 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78538 snap) (M.t76041 snap) in V.
 exact V.
Qed.
Lemma n78518 : Store.acc 78518%num s=run_binop Band 1 1 (Store.acc 78537%num s) (Store.acc 78534%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20751 ltac:(do 14 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78537 snap) (M.t78534 snap) in V.
 exact V.
Qed.
Lemma n78914 : Store.acc 78914%num s=run_binop (Bcomp Beq) 12 1 (Store.acc 78898%num s) (literal 1 [:: true]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20361 ltac:(do 15 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78898 snap) in V.
 exact V.
Qed.
Lemma n78913 : Store.acc 78913%num s=run_binop (Bcomp Beq) 7 1 (Store.acc 76037%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20362 ltac:(do 16 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76037 snap) in V.
 exact V.
Qed.
Lemma n78912 : Store.acc 78912%num s=run_binop Band 1 1 (Store.acc 78914%num s) (Store.acc 78913%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20363 ltac:(do 17 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78914 snap) (M.t78913 snap) in V.
 exact V.
Qed.
Lemma n78911 : Store.acc 78911%num s=run_binop (Bcomp Beq) 1 1 (Store.acc 75992%num s) (literal 1 [:: false]).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20364 ltac:(do 18 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t75992 snap) in V.
 exact V.
Qed.
Lemma n78541 : Store.acc 78541%num s=run_binop Band 1 1 (Store.acc 78912%num s) (Store.acc 78911%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20365 ltac:(do 19 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t78912 snap) (M.t78911 snap) in V.
 exact V.
Qed.
Lemma n78526 : Store.acc 78526%num s=run_binop Band 1 1 (Store.acc 76041%num s) (Store.acc 78541%num s).
Proof.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes snap _ _ (M.member lo_module_0_stmt_20745 ltac:(do 20 right;by left))) Logic.eq_refl.
 rewrite LoExpressionFacts.value_binary in V. cbn [LoFirrtl.type_of_fexpr] in V. rewrite (M.t76041 snap) (M.t78541 snap) in V.
 exact V.
Qed.
End Snap.
Print Assumptions n78526.
End CSRPortSystemNodes.
