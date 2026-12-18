From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import ParameterizedRFTransitionCone IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutFixed Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutFixed Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutFixed Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutFixed Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutFixed Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutFixed Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutFixed Require Import RFPortStorage RFPortCSRHistory CSRPortHistoryExtras.
From NutFixed Require PCPortQueue RFPortForwardQueueRead RFPortForwardQueuePush RFPortForwardQueueStep.
From NutFixed Require Import RFPortJointPCDual PCPortRegisters CSRPortQueuePush.
From NutFixed Require Import RFPortJointPCFetch CSRPortFrontendRoute FrontendPCTransport.
From NutFixed Require Import RFPortJointReservedRows RFPortJointReservedLegal CSRPortFrontendReplay RFPortJointWindow RFPortJointBus.
Module RFJointReservedPacket.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Section Trace.
Variables (choices:F.invalid_choices)(inputs:seq (VarOrder.T * seq bits))(start:C.circuit_state).
Hypothesis Init:ProtocolRun.initial_run choices inputs start.
Hypothesis Along:lo_assumptions_along choices inputs.
Definition admissible packet:= ~ (low 16 (Store.acc 83858%num packet) \in RFJointReservedRows.reserved).
Lemma written f past packet p : RFCSRPush.written f past=Some (packet,p) ->
 forall xs states rest, logged choices start xs states past ->
 samples inputs=xs++rest -> admissible packet.
Proof.
 induction past as [|s tail IH];first discriminate.
 cbn [RFCSRPush.written]. case Rst:(is_zero _);last discriminate.
 case Port:(RFCSRPush.select f s)=>[q|];move=> Hit xs states rest Log Whole;
 have [pre [prev [i [w [Tail [Value [E _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log;
 have Path:samples inputs=pre++i::rest by rewrite Whole E -cats1 -catA.
 - injection Hit as A B. subst packet p s.
   have [entry [[Live Word] Safe]]:=CSRPortFrontendReplay.CSRPortFrontendReplay.replay
     choices start inputs RFJointReservedLegal.accepted Init (RFJointReservedLegal.guard _ _ _ Init Along)
     pre _ _ _ _ w Path (RFJointBus.execution _ _ _ _ _ Tail).
   have Snap:=RFStorage.snapshot w.
   have Sel:CSRPortQueuePush.CSRPortQueuePush.select_source f (lane_store w) (view_types w)=Some q
      :=Logic.eq_trans (RFCSRPush.port Snap f) Port.
   have [Valid Q]:=CSRPortFrontendRoute.CSRPortFrontendRoute.selected Snap f _ _ Live Sel.
   destruct entry as [[id source]|];last discriminate.
   have W:=Word id source Logic.eq_refl.
   unfold admissible. move=> Projection. apply Safe.
   unfold lane_store in Projection,W.
   rewrite (CSRPortFrontendRoute.CSRPortFrontendRoute.route Snap) W
     ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent
     ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low
     (low_low _ (Logic.eq_refl true : 16<=64)) in Projection.
   exact Projection.
 - exact (IH Hit _ _ _ Tail Path).
Qed.
Theorem issued f past packet p : RFCSRPush.issued f past=Some (packet,p) ->
 forall xs states rest, logged choices start xs states past ->
 samples inputs=xs++rest -> admissible packet.
Proof.
 induction past as [|s tail IH];first discriminate.
 cbn [RFCSRPush.issued]. case:(is_zero _);move=> Hit xs states rest Log Whole;
 have [pre [prev [i [w [Tail [Value [E _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log;
 have Path:samples inputs=pre++i::rest by rewrite Whole E -cats1 -catA.
 - exact (IH Hit _ _ _ Tail Path).
 - exact (written _ _ _ _ Hit _ _ _ Tail Path).
Qed.
End Trace.
Print Assumptions issued.
End RFJointReservedPacket.
