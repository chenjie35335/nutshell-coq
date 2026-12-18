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
From NutFixed Require Import RFPortJointPageSuppress RFPortJointEnablePacket RFPortJointPCOrigin
 RFPortProduct RFPortStorage.
Module RFJointZeroPage.
Import ActualFlatEdgeView ActualRegisterLane CheckerRows.CheckerRows CSRPortData.CSRPortData
 CSRPortEventPacket.CSRPortEventPacket CSRPortEventPacked.CSRPortEventPacked
 CSRPortEventTrace.CSRPortEventTrace RFObservation.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table TE.vtyp R.eval_module.
Theorem ok choices init start xs states u w x past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs states (u::w::x::past) ->
 CSRPortEventRequests.CSRPortEventRequests.checked x u (origin past) ->
 is_zero (Store.acc 11610%num u)=false -> is_zero (Store.acc 8363%num x)=false ->
 is_zero (Store.acc 75730%num u)=false.
Proof.
 move=> Init Log [Flags _] V Live.
 have On:active u 11610%num=true:=negbT V.
 have [_ [_ [_ [_ [_ [_ [_ [_ [_ [Page _]]]]]]]]]]:=Flags On.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [issue [f [pkt [n [src [Packet Wr]]]]]]:=
    RFJointEnablePacket.origin _ _ _ _ _ _ _ Init Mid Live.
 have [Issued [Push [Pos _]]]:=Packet.
 have [r [prev [k [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices start _ _
     (RFCSRInstruction.issued _ _ _ _ Push) _ _ Old.
 subst pkt u.
 rewrite /origin Issued (positioned _ _ Pos) Push
    (RFJointPageSuppress.writes snap Wr)
    (CSRPortFetchPage.CSRPortFetchPage.actual (RFStorage.snapshot uv)) On andTb in Page.
 by rewrite /active negbK in Page.
Qed.
Print Assumptions ok.
End RFJointZeroPage.
