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
Module CSRPortIFUSatpChoice.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortIFURedirectCause.CSRPortIFURedirectCause CSRPortIFUResolvedChoice.CSRPortIFUResolvedChoice
 CSRPortPCIBFForecast.CSRPortPCIBFForecast CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Definition resolve (s:Store.t):=
 if lsb (Store.acc 76463%num s) then put (Store.acc 76528%num s)
 else if ~~is_zero (Store.acc 78351%num s) then put (inc (Store.acc 76034%num s) 4)
 else if ~~is_zero (Store.acc 77895%num s) then put (Store.acc 78443%num s)
 else if ~~is_zero (Store.acc 78459%num s) then put (Store.acc 78442%num s)
 else if lsb (Store.acc 76460%num s) then put (Store.acc 80782%num s)
 else Store.acc 8406%num s.
Theorem selected {choices phase states sample final} (v:edge_view choices phase states sample final) :
 let s:=lane_store v in
 CSRPortPCRedirect.CSRPortPCRedirect.execute s=CSRPortPCResolved.CSRPortPCResolved.pc (resolve s).
Proof.
 move=> s. have Snap:=ActualEdgeSnapshot.ActualEdgeSnapshot.snap v.
 have A:=CSRPortIFUSatpAdvance.CSRPortIFUSatpAdvance.advance Snap.
 change (Store.acc 78441%num s=put (inc (Store.acc 76034%num s) 4)) in A.
 have P:=CSRPortIFUSatpVector.CSRPortIFUSatpVector.priority v.
 have Q:=actual Snap.
 change (CSRPortPCRedirect.CSRPortPCRedirect.execute s=CSRPortPCResolved.CSRPortPCResolved.pc (issue s)) in Q.
 rewrite Q /issue /resolve /cause.
 case:(lsb (Store.acc 76463%num s));first reflexivity.
 unfold s in A |- *. rewrite P A /put.
 case:(is_zero (Store.acc 78351%num (lane_store v)));
 case:(is_zero (Store.acc 77895%num (lane_store v)));
 case:(is_zero (Store.acc 78459%num (lane_store v)));try reflexivity;
 cbn [negb orb]; rewrite ?ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent; reflexivity.
Qed.
Print Assumptions selected.
End CSRPortIFUSatpChoice.
