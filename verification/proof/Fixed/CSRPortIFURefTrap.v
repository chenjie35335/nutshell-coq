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
From NutFixed Require Import CSRPortData.
From NutFixed Require Import CSRPortDecode.
From NutFixed Require Import FixedCSRCommon FixedCSRSelect CSRPortIFURefDenial.
From NutFixed Require Import CSRPortIFURefSignal EventPortSources EventPortVector FixedCSRPermit.
Module CSRPortIFURefTrap.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData.
Section View.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem denied f:
 active s 11610%num=true ->
 FixedCSRSelect.FixedCSRSelect.active s f=true ->
 @FixedCSRPermit.FixedCSRPermit.insufficient s=true ->
 Store.acc 65837%num s=[::true] /\ active s 19315%num=true.
Proof.
 move=> Enter Code Low.
 have Gate:active s (FixedCSRSelect.FixedCSRSelect.op f)=true.
 { by rewrite /active (FixedCSRSelect.FixedCSRSelect.actual snap f) Code. }
 have Err:=CSRPortIFURefDenial.CSRPortIFURefDenial.blocked snap f Low.
 have Bad:=CSRPortIFURefSignal.CSRPortIFURefSignal.asserted snap f Enter Gate Err.
 split;first exact Bad.
 rewrite /active (EventPortSources.EventPortSources.reference_decision snap)
   /EventPortSources.EventPortSources.physical Bad.
 by case:(is_zero (Store.acc 70270%num s)).
Qed.
Corollary u_satp f:
 active s 11610%num=true ->
 FixedCSRSelect.FixedCSRSelect.active s f=true ->
 Store.acc 19164%num s=zeros 2 -> Store.acc 19671%num s=from_nat 12 384 ->
 active s 19315%num=true.
Proof.
 move=> Live Fire Mode Addr.
 have Low:@FixedCSRPermit.FixedCSRPermit.insufficient s=true
    by rewrite /FixedCSRPermit.FixedCSRPermit.insufficient Mode Addr.
 exact (proj2 (denied f Live Fire Low)).
Qed.
End View.
Print Assumptions denied.
Print Assumptions u_satp.
End CSRPortIFURefTrap.
