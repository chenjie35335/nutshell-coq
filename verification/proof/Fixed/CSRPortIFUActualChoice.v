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
Module CSRPortIFUActualChoice.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCIBFForecast.CSRPortPCIBFForecast CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Definition flag (s:Store.t) (i:VarOrder.T):=lsb (Store.acc i s).
Definition alu (s:Store.t):=
 if flag s 76119%num && flag s 80852%num then
   if ~~flag s 80788%num && flag s 80819%num then
     if flag s 80999%num then CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential s
     else Store.acc 8406%num s
   else put (Store.acc 80789%num s)
 else Store.acc 8406%num s.
Definition address (s:Store.t):=
 if flag s 76463%num then put (Store.acc 76528%num s)
 else if ~~is_zero (Store.acc 78351%num s) then put (inc (Store.acc 76034%num s) 4)
 else if ~~is_zero (Store.acc 77895%num s) then put (Store.acc 78443%num s)
 else if ~~is_zero (Store.acc 78459%num s) then put (Store.acc 78442%num s)
 else alu s.
Theorem actual {choices phase states sample final} (v:edge_view choices phase states sample final) :
 let s:=lane_store v in
 CSRPortPCRedirect.CSRPortPCRedirect.execute s=CSRPortPCResolved.CSRPortPCResolved.pc (address s).
Proof.
 move=> s.
 have B:=CSRPortIFUBranchNext.CSRPortIFUBranchNext.derived v.
 rewrite /CSRPortIFUBranchNext.CSRPortIFUBranchNext.next
  (CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.advance v)
  /CSRPortIFUBranchAdvance.CSRPortIFUBranchAdvance.sequential /put
  ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in B.
 change (CSRPortIFUBranchNext.CSRPortIFUBranchNext.choose s=alu s) in B.
unfold s in B |- *. rewrite (CSRPortIFUSatpChoice.CSRPortIFUSatpChoice.selected v).
 by rewrite /address -B.
Qed.
Print Assumptions actual.
End CSRPortIFUActualChoice.
