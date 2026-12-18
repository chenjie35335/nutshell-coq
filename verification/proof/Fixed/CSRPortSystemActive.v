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
From NutFixed Require Import CSRPortReturnNodes CSRPortWritePolicy CSRPortOpcode DUTAdd64Cone.
From NutFixed Require Import CSRPortReturnActive CSRPortSystemNodes.
Module CSRPortSystemActive.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortSystemNodes.CSRPortSystemNodes CSRPortOpcode.CSRPortOpcode CSRPortReturnActive.CSRPortReturnActive.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition mode x w n:=testR 2 w (from_nat w n) (Store.acc 76658%num x).
Definition ecall x w n:=mode x w n && selects x 1 0.
Definition breakpoint x:=selects x 1 1.
Lemma privilege a b c d e : size a = 1 -> size b = 1 -> size c = 1 -> size d = 1 -> size e = 1 ->
 ~~is_zero (run_binop Band 1 1 (run_binop Band 1 1 e a) (run_binop Band 1 1 (run_binop Band 1 1 b c) d))=
 (~~is_zero e && (~~is_zero a && ~~is_zero c && ~~is_zero d && ~~is_zero b)).
Proof.
 move=> A B D E J.
 rewrite (combine _ _ _ _ (one _) B D E).
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ J A).
 by case:(is_zero e).
Qed.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma a78526:active s 78526%num=breakpoint s.
Proof.
 rewrite /breakpoint /selects /ready /active /testR (n78526 snap) (n78541 snap) (n78912 snap)
 (n78914 snap) (n78913 snap) (n78911 snap).
 apply combine;[exact (unit_width snap)|apply one|apply one|apply one].
Qed.
Lemma a78516:active s 78516%num=ecall s 2 3.
Proof.
 rewrite /ecall /mode /selects /ready /active /testR (n78516 snap) (n78539 snap) (n78540 snap)
 (n78534 snap) (n78908 snap) (n78910 snap) (n78909 snap) (n78907 snap).
 apply privilege;[exact (unit_width snap)|apply one|apply one|apply one|apply one].
Qed.
Lemma a78517:active s 78517%num=ecall s 1 0.
Proof.
 rewrite /ecall /mode /selects /ready /active /testR (n78517 snap) (n78535 snap) (n78536 snap)
 (n78534 snap) (n78908 snap) (n78910 snap) (n78909 snap) (n78907 snap).
 apply privilege;[exact (unit_width snap)|apply one|apply one|apply one|apply one].
Qed.
Lemma a78518:active s 78518%num=ecall s 1 1.
Proof.
 rewrite /ecall /mode /selects /ready /active /testR (n78518 snap) (n78537 snap) (n78538 snap)
 (n78534 snap) (n78908 snap) (n78910 snap) (n78909 snap) (n78907 snap).
 apply privilege;[exact (unit_width snap)|apply one|apply one|apply one|apply one].
Qed.
Theorem quiet : ready s=false ->
 active s 78526%num=false /\ active s 78516%num=false /\ active s 78517%num=false /\ active s 78518%num=false.
Proof.
 move=> Q. rewrite a78526 a78516 a78517 a78518 /ecall /breakpoint /selects Q.
 simpl. by rewrite !andbF.
Qed.
Theorem six f : Store.acc 76037%num s=from_nat 7 (f3 f) ->
 active s 78526%num=false /\ active s 78516%num=false /\ active s 78517%num=false /\ active s 78518%num=false.
Proof.
 move=> V. apply quiet. rewrite /ready V.
 case:(active s 76041%num);by destruct f.
Qed.
End Snap.
Print Assumptions quiet.
Print Assumptions six.
End CSRPortSystemActive.
