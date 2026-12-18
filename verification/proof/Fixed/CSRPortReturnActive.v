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
Module CSRPortReturnActive.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortDecode.CSRPortDecode
 CSRPortReturnNodes.CSRPortReturnNodes CSRPortOpcode.CSRPortOpcode.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition ready x := active x 76041%num && testR 7 1 [::false] (Store.acc 76037%num x)
 && testR 1 1 [::false] (Store.acc 75992%num x).
Definition selects x w n := ready x && testR 12 w (from_nat w n) (Store.acc 78898%num x).
Lemma one (x:bits) : size (C.fit (Fuint 1) x) = 1.
Proof. by rewrite dut_fit_uint_low size_low. Qed.
Lemma combine a b c d : size a = 1 -> size b = 1 -> size c = 1 -> size d = 1 ->
 ~~is_zero (run_binop Band 1 1 a (run_binop Band 1 1 (run_binop Band 1 1 b c) d))=
 (~~is_zero a && ~~is_zero c && ~~is_zero d && ~~is_zero b).
Proof.
 move=> A B D E.
 have L:size (run_binop Band 1 1 b c) = 1 by apply one.
 have K:size (run_binop Band 1 1 (run_binop Band 1 1 b c) d) = 1 by apply one.
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ A K).
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ L E).
 rewrite (CSRPortWritePolicy.CSRPortWritePolicy.band _ _ B D).
 by case:(is_zero a);case:(is_zero b);case:(is_zero c);case:(is_zero d).
Qed.
Definition idle x:= active x 78033%num=false /\ active x 78131%num=false /\ active x 78233%num=false.
Section Snap.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Lemma unit_width : size (Store.acc 76041%num s) = 1.
Proof. rewrite (path_value snap _ _ _ _ enable). exact (one _). Qed.
Lemma a78033 : active s 78033%num=selects s 2 2.
Proof.
 rewrite /selects /ready /active /testR (n78033 snap) (n78332 snap) (n78895 snap)
  (n78897 snap) (n78896 snap) (n78894 snap).
 apply combine;[exact unit_width|apply one|apply one|apply one].
Qed.
Lemma a78131 : active s 78131%num=selects s 9 258.
Proof.
 rewrite /selects /ready /active /testR (n78131 snap) (n78334 snap) (n78900 snap)
  (n78902 snap) (n78901 snap) (n78899 snap).
 apply combine;[exact unit_width|apply one|apply one|apply one].
Qed.
Lemma a78233 : active s 78233%num=selects s 10 770.
Proof.
 rewrite /selects /ready /active /testR (n78233 snap) (n78335 snap) (n78904 snap)
  (n78906 snap) (n78905 snap) (n78903 snap).
 apply combine;[exact unit_width|apply one|apply one|apply one].
Qed.
Theorem quiet : ready s=false -> idle s.
Proof. move=> R. by rewrite /idle a78033 a78131 a78233 /selects R. Qed.
Theorem six f : Store.acc 76037%num s=from_nat 7 (f3 f) -> idle s.
Proof.
 move=> V. apply quiet. rewrite /ready V.
 case:(active s 76041%num);by destruct f.
Qed.
End Snap.
Print Assumptions quiet.
Print Assumptions six.
End CSRPortReturnActive.
