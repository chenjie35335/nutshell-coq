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
From NutFixed Require Import CSRPortIFUFlagTypes CSRPortIFUJumpTypes CSRPortIFUFlags.
From NutFixed Require Import CSRPortIFUSatpVector CSRPortPCIBFPorts CSRPortPCIBFForecast.
From NutFixed Require Import CSRPortIFUSatpAdvance CSRPortIFUResolvedChoice CSRPortPCRedirect CSRPortPCResolved CSRPortIFURedirectCause.
From NutFixed Require Import CSRPortIFUSatpChoice CSRPortIFUBranchAdvance CSRPortIFUBranchDecision CSRPortIFUBranchNext.
From NutFixed Require Import CSRPortIFUActualChoice CSRPortIFUResolvedFU CSRPortUnitRetire CSRPortIFUFlags ActualEdgeSnapshot.
Module CSRPortIFUExecUnit.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows
 CSRPortIFUFlags.CSRPortIFUFlags CSRPortIFUActualChoice.CSRPortIFUActualChoice.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Section Edge.
Context {choices phase previous sample states} (v:edge_view choices phase previous sample states).
Local Notation x:=(lane_store v).
Theorem dispatch:
 Store.acc 8367%num x=zeros 3 ->
 Store.acc 8409%num x=[::true] -> Store.acc 8351%num x=[::false] ->
 Store.acc 76463%num x=[::false] /\ Store.acc 76119%num x=[::true] /\
 Store.acc 78351%num x=[::false] /\ Store.acc 78459%num x=[::false].
Proof.
 move=> U Live Clean.
 have [Gate Arm]:=CSRPortIFUResolvedFU.CSRPortIFUResolvedFU.dispatch v false false false true false U Live Clean.
 have H:Store.acc 76041%num x=[::false].
 { unfold lane_store in U,Live,Clean |- *.
   by rewrite (proj1 (CSRPortUnitRetire.CSRPortUnitRetire.front (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v))) U Live Clean. }
 have Q:Store.acc 79257%num x=[::false] by rewrite (g79257 v) /hit H.
 have B:Store.acc 79255%num x=[::false] by rewrite (g79255 v) /hit Q.
 have C0:Store.acc 78529%num x=[::false] by rewrite (g78529 v) /hit B.
 refine (conj Gate (conj Arm (conj _ _))).
 - rewrite (g78351 v) /hit C0. by case:(lsb _).
 by rewrite (g78459 v) /hit H.
Qed.
End Edge.
Print Assumptions dispatch.
End CSRPortIFUExecUnit.
