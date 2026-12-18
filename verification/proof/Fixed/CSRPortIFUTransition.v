From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRunPrefixSamples LoExpressionFacts ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic CheckerRows CheckerSnapshot CheckerWiring MemoryDataRequest EventPortCommit.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import ForwardNodes RFPortJointBits RFPortJointFlushLine CSRPortFrontendRoute CSRPortPCFlush.
From NutFixed Require Import TLBExecution ActualEdgeSnapshot CSRPortIFUTagTypes CSRPortIFUCacheTypes IBF91Cone CSRPortPCFetchFrontier.
From NutFixed Require Import CSRPortIFUReadyTypes.
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortModeRegisters CSRPortModeLogic CSRPortModeDriver CSRPortIFUFlags CSRPortIFUVM CSRPortData CSRPortIFURenew CSRPortIFUBlocked CSRPortIFUSatpHold CSRPortPCFIFO.
Module CSRPortIFUTransition.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortModeLogic.CSRPortModeLogic CSRPortModeRegisters.CSRPortModeRegisters
 CSRPortIFUFlags.CSRPortIFUFlags CSRPortData.CSRPortData CSRPortPCFIFO.CSRPortPCFIFO.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Hypothesis Width:size (Store.acc 76658%num x)= 2.
Lemma stays_machine:
 is_zero (Store.acc 78033%num x)=true ->
 is_zero (Store.acc 78131%num x)=true ->
 is_zero (Store.acc 78233%num x)=true ->
 lsb (Store.acc 5866%num x)=false ->lsb (Store.acc 5866%num y)=false.
Proof.
 move=> A B D Off. apply (CSRPortIFUVM.CSRPortIFUVM.priv v w);last exact Off.
 have Step:=carry w Dut _ (view_root v). cbn [reg] in Step.
 rewrite (CSRPortModeDriver.CSRPortModeDriver.dut_next v) in Step.
 have Disabled:active x 77999%num=false.
 { rewrite /active (g77999 v) /hit (CSRPortIFUVM.CSRPortIFUVM.mode v Width) Off andbF. reflexivity. }
 rewrite Step /dut Disabled. case:(active x 76042%num);first by right.
 case:(active x 77895%num);first by right.
 left. by rewrite /active A B D.
Qed.
Theorem stable:
 is_zero (Store.acc 205%num x)=true ->clear y=false ->
 is_zero (Store.acc 5851%num x)=false ->is_zero (Store.acc 5851%num y)=false.
Proof.
 move=> Warm Clean Prev.
 have [NoWrite [A [B D]]]:=CSRPortIFUBlocked.CSRPortIFUBlocked.controls v w Warm Clean.
 have Satp:=CSRPortIFUSatpHold.CSRPortIFUSatpHold.preserve v w (CSRPortIFUVM.CSRPortIFUVM.reset v Warm) NoWrite.
 have Equal:=CSRPortIFUVM.CSRPortIFUVM.same_satp v w Satp.
 rewrite (CSRPortIFURenew.CSRPortIFURenew.mode v) (g5845 v) /hit in Prev.
 rewrite (CSRPortIFURenew.CSRPortIFURenew.mode w) (g5845 w) /hit Equal.
 case Enable:(lsb (Store.acc 5867%num x));last reflexivity.
 rewrite Enable in Prev.
 have Off:lsb (Store.acc 5866%num x)=false:=Prev.
 by rewrite (stays_machine A B D Off).
Qed.
End Pair.
Print Assumptions stable.
End CSRPortIFUTransition.
