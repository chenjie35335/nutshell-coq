From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
  LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations
  LoFormalSnapshots LoFormalVerification LoVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoEvalInputs LoExpressionFacts LoRunPrefixSamples LoRootInstances LoRFRegisterFacts LoRFInitializationFacts TLBRegisterProjection X0ConnectionEquations ParameterizedRFTransitionCone.
From NutFixed Require Import UpdatedStatic TLBExecution ResetExecution CheckerRows CheckerSnapshot CheckerWiring CSRTypePath PCPortRegisters CSRPortDecode.
From NutFixed Require Import PCPortQueue.
From NutFixed Require Import CSRPortEventQueueBanks CSRPortEventQueueRead CSRPortEventQueuePushTypes.
From NutFixed Require Import CSRPortEventQueuePush.
From NutFixed Require Import CSRPortEventQueueStep CSRPortQueueCursor.
From NutFixed Require Import RFPortObservation RFPortCSRHistory CSRPortHistoryExtras ActualEdgeSnapshot.
From NutFixed Require CSRPortEventOrigin CSRPortEventCapture CSRPortEventBanks.
From NutFixed Require Import CSRPortData CSRPortIllegal CSRPortLocal CSRPortALU CSRPortGateWords CSRPortAbsentNodes ActualEdgeSnapshot.
From NutFixed Require Import CSRPortIFUSatpChoice CSRPortIFUResolvedFU CSRPortIFUSatpVector CSRPortIFUSatpDenial
 CSRPortIFUSatpIllegal CSRPortPCRedirect CSRPortPCResolved CSRPortPCIBFPorts CSRPortPCIBFForecast.
Module CSRPortIFUSatpCase.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortIFUSatpDenial.CSRPortIFUSatpDenial CSRPortPCIBFPorts.CSRPortPCIBFPorts
 CSRPortPCIBFForecast.CSRPortPCIBFForecast.
Theorem collision {choices phase states sample final} (v:edge_view choices phase states sample final):
 R.eval_module choices phase 1 [::lo_module_0] 0%num [::] states sample false=Some final ->
 let s:=lane_store v in
 zero_write s ->
 active s 77895%num=true /\ Store.acc 78351%num s=[::true] /\
 CSRPortPCRedirect.CSRPortPCRedirect.execute s=CSRPortPCResolved.CSRPortPCResolved.pc (put (inc (Store.acc 76034%num s) 4)).
Proof.
 move=> Eval s D.
 have [Wen [_ Illegal]]:=conflict v Eval D.
 have [U [V [K [_ [_ [A _]]]]]]:=D.
 have T:=CSRPortIFUSatpIllegal.CSRPortIFUSatpIllegal.raised (ActualEdgeSnapshot.ActualEdgeSnapshot.snap v) V K Illegal.
 have F:=CSRPortIFUSatpVector.CSRPortIFUSatpVector.satp v A Wen.
 have [Clear _]:=CSRPortIFUResolvedFU.CSRPortIFUResolvedFU.dispatch v true true false true false U V K.
 refine (conj T (conj F _)).
 change (Store.acc 76463%num (lane_store v)=[::false]) in Clear.
 by rewrite /s (CSRPortIFUSatpChoice.CSRPortIFUSatpChoice.selected v) /CSRPortIFUSatpChoice.CSRPortIFUSatpChoice.resolve Clear F.
Qed.
Print Assumptions collision.
End CSRPortIFUSatpCase.
