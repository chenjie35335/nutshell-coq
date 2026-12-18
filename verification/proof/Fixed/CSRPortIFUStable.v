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
Module CSRPortIFUStable.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone CheckerRows.CheckerRows ForwardNodes.ForwardNodes
 ActualFlatEdgeView ActualRegisterLane.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp S.base dictionary.
Import CSRPortIFUVM.CSRPortIFUVM CSRPortModeLogic.CSRPortModeLogic CSRPortModeRegisters.CSRPortModeRegisters
 CSRPortIFUFlags.CSRPortIFUFlags CSRPortData.CSRPortData CSRPortPCFIFO.CSRPortPCFIFO.
Section Pair.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Lemma identical:
 Store.acc 76658%num y=C.fit (Fuint 2) (Store.acc 76658%num x) ->
 Store.acc 5866%num y=Store.acc 5866%num x.
Proof.
 have sv:=ActualEdgeSnapshot.snap v. have sw:=ActualEdgeSnapshot.snap w.
 have [_ U]:=node_legacy _ _ _ _ _ _ _ (S.nodes sv _ _ (find_member _ m5866)) Logic.eq_refl.
 have [_ V]:=node_legacy _ _ _ _ _ _ _ (S.nodes sw _ _ (find_member _ m5866)) Logic.eq_refl.
 rewrite value_binary value_ref value_literal in U. rewrite value_binary value_ref value_literal in V. cbn [L.type_of_fexpr] in U,V.
 rewrite (CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths sv 168%num 2 ltac:(vm_compute;reflexivity)) (path_value sv _ _ _ _ p168) in U.
 rewrite (CSRPortIFUFlagTypes.CSRPortIFUFlagTypes.widths sw 168%num 2 ltac:(vm_compute;reflexivity)) (path_value sw _ _ _ _ p168) in V.
 rewrite /lane_store U V. by move=> ->;rewrite fitted_twice.
Qed.
Theorem invariant:
 is_zero (Store.acc 205%num x)=true ->clear y=false ->
 is_zero (Store.acc 77895%num x)=true ->
 is_zero (Store.acc 5851%num y)=is_zero (Store.acc 5851%num x).
Proof.
 move=> Warm Clean Silent.
 have [NoWrite [A [B D]]]:=CSRPortIFUBlocked.CSRPortIFUBlocked.controls v w Warm Clean.
 have Reset:=CSRPortIFUVM.CSRPortIFUVM.reset v Warm.
 have Satp:=CSRPortIFUSatpHold.CSRPortIFUSatpHold.preserve v w Reset NoWrite.
 have Equal:=CSRPortIFUVM.CSRPortIFUVM.same_satp v w Satp.
 have Step:=carry w Dut _ (view_root v). cbn [reg] in Step.
 rewrite (CSRPortModeDriver.CSRPortModeDriver.dut_next v) in Step.
 rewrite /dut /active Reset Silent A B D in Step.
 have Mode:=identical Step.
 by rewrite (CSRPortIFURenew.CSRPortIFURenew.mode v) (CSRPortIFURenew.CSRPortIFURenew.mode w)
   (g5845 v) (g5845 w) /hit Equal Mode.
Qed.
End Pair.
Print Assumptions invariant.
End CSRPortIFUStable.
