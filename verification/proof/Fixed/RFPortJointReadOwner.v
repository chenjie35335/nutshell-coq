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
From NutFixed Require Import RFPortStorage RFPortIMC RFPortJoint RFPortPaired DUTAdd64Cone.
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import RFPortJointRecognized RFPortJointLoadSlot RFPortJointBusyPair RFPortJointLoadState RFPortJointClearHistory RFPortJointLoadPartial RFPortLoadHistoryControl
 RFPortJointLoadPolicy RFPortLoadReference RFPortLoadISAName.
From NutFixed Require Import RFPortJointLoadClock RFPortJointWBChoice RFPortJointLoadIdle RFPortJointIdleHistory.
From NutFixed Require Import RFPortJointReadReceipt RFPortJointReadHistory.
Module RFJointReadOwner.
Import LoRunPrefixSamples.LoRunPrefixSamples.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Theorem actual choices inputs result start xs states u w d sent past rest e op:
 generated_lo_run choices inputs=Some result -> lo_assumptions_along choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 RFJointClearHistory.page_ok choices inputs start ->
 RFJointReadHistory.responses choices inputs start op ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++rest ->
 logged choices start xs states (u::w::d::sent::past) ->
 RFJointActive.valid u -> RFJointActive.fired d ->
 RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 RFJointRecognized.fronts u d (sent::past) ->
 selected e u=Some (ReferenceLoads.output op) ->
 is_zero (Store.acc 13%num (if RFLoadControl.narrow op then sent else d))=false.
Proof.
 move=> Run Along Init Page Response Seq Log Valid Fire NZ Front Sel.
 unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
 have [Unit Tag]:=RFJointLoadSlot.decoded choices inputs start xs states u w d (sent::past) e op
   Init Log Valid NZ Sel (proj2 Front).
 have Clear:=proj1 (proj1 Front) Unit.
 have All:=RFJointLoadIdle.every _ _ _ _ _ _ (RFJointIdleHistory.always _ _ Along) Init Log rest Seq.
 have Idle:=List.Forall_inv (List.Forall_inv_tail (List.Forall_inv_tail All)).
 have [p [prev [i [uv [Tail [_ [Eq1 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Log.
 have [q [old [j [wv [Mid [_ [Eq2 _]]]]]]]:=RFJointWindow.peel _ _ _ _ _ _ Tail.
 have Full:samples inputs=q++j::i::rest by rewrite Seq Eq1 Eq2 -!cats1 -!catA.
 have Clean:=RFJointClearHistory.no_abort choices inputs start Init Along Page.
 have State:=RFJointLoadState.actual choices _ start q old d (sent::past) op Init Mid Fire Unit Idle Tag Clear.
 exact (RFJointReadReceipt.classified choices inputs start result Init Run Along Page op Response
     q _ _ _ _ _ Full Mid State Tag).
Qed.
Print Assumptions actual.
End RFJointReadOwner.
