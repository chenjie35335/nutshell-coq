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
From NutFixed Require Import RFPortJointCSRDenied.
Module RFJointCSRTrap.
Import CheckerRows.CheckerRows CSRPortData.CSRPortData.
Section View.
Context {choices phase states st te} (snap:S.snapshot choices phase states st te).
Local Notation s:=(C.current_values st).
Theorem denied f:
 active s 11610%num=true ->
 is_zero (Store.acc (FixedCSRSelect.FixedCSRSelect.op f) s)=false ->
 is_zero (Store.acc (FixedCSRPermit.FixedCSRPermit.legal f) s)=true ->
 active s 19315%num=true.
Proof.
 move=> Enter Code Low.
 have Gate:active s (FixedCSRSelect.FixedCSRSelect.op f)=true:=negbT Code.
 have Err:=RFJointCSRDenied.denied_error snap f Low.
 have Bad:=CSRPortIFURefSignal.CSRPortIFURefSignal.asserted snap f Enter Gate Err.
 rewrite /active (EventPortSources.EventPortSources.reference_decision snap)
   /EventPortSources.EventPortSources.physical Bad.
 by case:(is_zero (Store.acc 70270%num s)).
Qed.
End View.
Print Assumptions denied.
End RFJointCSRTrap.
