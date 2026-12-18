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
From NutFixed Require Import CSRPortData CSRPortXRetCheck CSRPortXRetDUT CSRPortXRetSignal
 CSRPortReturnTest CSRPortAlternate.
Module CSRPortXRetLocal.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData CSRPortXRetCheck.CSRPortXRetCheck.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp.
Definition encoding n:=from_nat 20 115 ++ from_nat 12 n.
Definition non_machine s:=Store.acc 19164%num s=from_nat 2 0 \/
 Store.acc 19164%num s=from_nat 2 1 \/ Store.acc 19164%num s=from_nat 2 2.
Definition forbidden_s s:=Store.acc 19164%num s=from_nat 2 0 \/
 (Store.acc 19164%num s=from_nat 2 1 /\ tsr (Store.acc 21061%num s)=true).
Section Ref.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation y:=(C.current_values st).
Lemma illegal_m : active y 11610%num=true -> Store.acc 19145%num y=encoding 770 ->
 non_machine y -> Store.acc 65837%num y=[::true].
Proof.
 move=> Live Enc Mode. apply (CSRPortXRetSignal.CSRPortXRetSignal.asserted snap Live).
 have Tag:active y 45115%num=true.
 { rewrite /active (proj1 (CSRPortReturnTest.CSRPortReturnTest.commands snap))
    /CSRPortReturnTest.CSRPortReturnTest.encoded Enc. by vm_compute. }
 rewrite /CSRPortXRetSignal.CSRPortXRetSignal.denied Tag (proj1 (flags snap)).
 by case:Mode=>[->|[->|->]].
Qed.
Lemma illegal_s: active y 11610%num=true -> Store.acc 19145%num y=encoding 258 ->
 forbidden_s y -> Store.acc 65837%num y=[::true].
Proof.
 move=> Live Enc Mode. apply (CSRPortXRetSignal.CSRPortXRetSignal.asserted snap Live).
 have Tag:active y 45344%num=true.
 { rewrite /active (proj2 (CSRPortReturnTest.CSRPortReturnTest.commands snap))
    /CSRPortReturnTest.CSRPortReturnTest.encoded Enc. by vm_compute. }
 rewrite /CSRPortXRetSignal.CSRPortXRetSignal.denied Tag (proj2 (flags snap)) andTb.
 case:Mode=>[->|[-> T]].
 - by case:(tsr (Store.acc 21061%num y));case:(active y 45115%num && ~~active y 45128%num).
 by rewrite T;case:(active y 45115%num && ~~active y 45128%num).
Qed.
End Ref.
Section Pair.
Context {choices p0 p1 s0 s1 st0 st1 te0 te1}
 (v:S.snapshot choices p0 s0 st0 te0) (u:S.snapshot choices p1 s1 st1 te1).
Local Notation x:=(C.current_values st0).
Local Notation y:=(C.current_values st1).
Theorem illegal_m_pair : CSRPortXRetDUT.CSRPortXRetDUT.jump x 770 ->
 active y 11610%num=true -> Store.acc 19145%num y=encoding 770 -> non_machine y ->
 active x 78233%num=true /\ active x 78525%num=false /\ active y 65837%num=true.
Proof.
 move=> J Live Enc Bad. have [Go Off]:=CSRPortXRetDUT.CSRPortXRetDUT.mret v J.
 split;first exact Go. split;first exact Off.
 by rewrite /active (illegal_m u Live Enc Bad).
Qed.
Theorem illegal_s_pair : CSRPortXRetDUT.CSRPortXRetDUT.jump x 258 ->
 active y 11610%num=true -> Store.acc 19145%num y=encoding 258 -> forbidden_s y ->
 active x 78131%num=true /\ active x 78525%num=false /\ active y 65837%num=true.
Proof.
 move=> J Live Enc Bad. have [Go Off]:=CSRPortXRetDUT.CSRPortXRetDUT.sret v J.
 split;first exact Go. split;first exact Off.
 by rewrite /active (illegal_s u Live Enc Bad).
Qed.
End Pair.
Print Assumptions illegal_m_pair.
Print Assumptions illegal_s_pair.
End CSRPortXRetLocal.
