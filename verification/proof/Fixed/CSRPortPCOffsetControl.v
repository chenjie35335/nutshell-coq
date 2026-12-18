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
From NutFixed Require Import TLBExecution ActualEdgeSnapshot RFPortObservation RFPortProduct
 RFPortCSRHistory RFPortJointFormatRef CSRPortPCBitsControl CSRPortPCOffsetHistory CSRPortPCOffsetPair
 CSRPortPCOffsetWord CSRPortPCResident CSRPortHistoryExtras CSRPortPCObserved CSRPortPCPulse PCPortQueue.
From NutFixed Require Import CSRPortPCOffsetLink CSRPortPCCompactLink CSRPortPCCompactBits.
Module CSRPortPCOffsetControl.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Inductive encoding u past:bool->Prop:=
| Standard v:CSRPortPCBitsControl.CSRPortPCBitsControl.eligible v ->
 RFJointFormatRef.arm_at u 64 v ->
 CSRPortPCOffsetLink.CSRPortPCOffsetLink.decoded past (CSRPortPCBitsControl.CSRPortPCBitsControl.branch v) ->
 encoding u past (CSRPortPCBitsControl.CSRPortPCBitsControl.branch v)
| Compact v:RFJointFormatRef.arm_at u 64 (CSRPortPCCompactBits.CSRPortPCCompactBits.node v) ->
 CSRPortPCCompactLink.CSRPortPCCompactLink.decoded past (CSRPortPCCompactBits.CSRPortPCCompactBits.branch v) ->
 encoding u past (CSRPortPCCompactBits.CSRPortPCCompactBits.branch v).
Theorem aligned choices init start xs final u w x past (c:bool):
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::x::past) ->
 is_zero (Store.acc 11610%num u)=false -> is_zero (Store.acc 75730%num u)=false ->
 CSRPortPCPulse.CSRPortPCPulse.fires w=true ->
 encoding u past c ->
 low 39 (Store.acc 52564%num u)=low 39 (Store.acc (if c then 76074%num else 76116%num) x).
Proof.
 move=> Init Log Live Normal Fire Route. destruct Route as [v Good Pick Dec|v Pick Dec].
 - exact (CSRPortPCOffsetLink.CSRPortPCOffsetLink.aligned _ _ _ _ _ _ _ _ _ v Init Log Live Normal Fire Good Pick Dec).
 exact (CSRPortPCCompactLink.CSRPortPCCompactLink.aligned _ _ _ _ _ _ _ _ _ v Init Log Live Normal Fire Pick Dec).
Qed.
Print Assumptions aligned.
End CSRPortPCOffsetControl.
