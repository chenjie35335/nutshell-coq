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
Module CSRPortIFUSatpAdvance.
Import CheckerRows.CheckerRows ActualFlatEdgeView ActualRegisterLane
 CSRPortPCIBFForecast.CSRPortPCIBFForecast CSRPortPCIBFPorts.CSRPortPCIBFPorts.
Theorem advance {choices phase states st te} (snap:S.snapshot choices phase states st te) :
 let s:=C.current_values st in
 Store.acc 78441%num s=put (inc (Store.acc 76034%num s) 4).
Proof.
 exact (proj2 (add4 snap 78457%num 76034%num 78441%num
  CSRPortIFUSatpVector.CSRPortIFUSatpVector.m78457
  CSRPortIFUSatpVector.CSRPortIFUSatpVector.m78441
  (CSRPortIFUJumpTypes.CSRPortIFUJumpTypes.widths snap 76034%num 39 ltac:(vm_compute;reflexivity)))).
Qed.
Print Assumptions advance.
End CSRPortIFUSatpAdvance.
