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
From NutFixed Require Import CSRPortData CSRPortEventPacket CSRPortEventPacked CSRPortEventTrace
 CSRPortEventRequests CSRPortEventClear CSRPortEventFunction CSRPortFunctionPage CSRPortFetchPage
 CSRPortLoggedPacket CSRPortModeTime CSRPortTransaction CSRPortOpcode CSRPortOwnedOperation
 RFPortRun EventPortCommit.
From NutFixed Require Import CSRPortDecoderFault.
Module RFJointEventEnable.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventTrace.CSRPortEventTrace.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem granted {choices phase states st te} (snap:S.snapshot choices phase states st te) x past:
 let y:=C.current_values st in
 is_zero (Store.acc 11610%num y)=false ->
 Store.acc 75994%num x=[::true] ->
 Store.acc 19145%num y<>from_nat 32 19 ->
 CSRPortEventRequests.CSRPortEventRequests.checked x y (origin past) ->
 CSRPortEventClear.CSRPortEventClear.pass (origin past).
Proof.
 move=> y V EX NotNop [Flags Async].
 have Live:active y 11610%num=true:=negbT V.
 have Ok:=CSRPortFetchPage.CSRPortFetchPage.ordinary snap Live NotNop.
 have [_ [Access [_ [_ [_ [_ [_ [_ [_ [Page _]]]]]]]]]]:=Flags Live.
 have On:active x 75994%num=true by rewrite /active EX.
 have [Quiet _]:=Async On.
 move:Quiet Access Page. case:(origin past)=>[[pkt p]|];last by [].
 move=> Quiet Access Page. split;first by rewrite Quiet.
 exact (conj Access (Logic.eq_trans Page Ok)).
Qed.
Print Assumptions granted.
End RFJointEventEnable.
