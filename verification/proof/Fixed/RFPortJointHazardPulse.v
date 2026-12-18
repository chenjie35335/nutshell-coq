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
From NutProof Require Import MscratchWriteOwnerZero.
From NutFixed Require Import EventPortCommit EventPortCommitRegisters RFPortJointWritePulse
 RFPortJointWenCapture RFPortForwardDestCapture EdgeSnapshot.
From NutFixed Require Import RFPortJointWriteAtEX RFPortJointHazardClean RFPortJointHazardData RFPortJointWBEnable.
Module RFJointHazardPulse.
Import EventPortCommitRegisters.EventPortCommitRegisters ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module.
Section Step.
Context {choices p0 p1 older i0 s0 i1 s1}
 (v:edge_view choices p0 older i0 s0) (w:edge_view choices p1 s0 i1 s1).
Local Notation x:=(lane_store v).
Local Notation y:=(lane_store w).
Lemma fired : is_zero (Store.acc 8429%num y)=false ->
 is_zero (Store.acc 8856%num x)=false.
Proof.
 move=> W. have Valid:=RFJointWritePulse.valid (EdgeSnapshot.snapshot w) W.
 have U:is_zero (Store.acc 8321%num y)=false by unfold lane_store;rewrite Valid.
 unfold lane_store in U.
 rewrite (path_value (EdgeSnapshot.snapshot w) _ _ _ _ EventPortCommit.EventPortCommit.wb_valid) in U.
 have [T V]:=EventPortCommit.EventPortCommit.valid_mux (EdgeSnapshot.snapshot v).
 have D:=live v ValidWB w T (EventPortCommit.EventPortCommit.unfit _ _ U).
 cbn [data lane_store] in D. rewrite V in D. exact (proj2 (EventPortCommit.EventPortCommit.decompose _ _ D)).
Qed.
Theorem captured :
 is_zero (Store.acc 7680%num y)=false -> is_zero (Store.acc 8856%num x)=false ->
 Store.acc 8427%num y=Store.acc 8419%num x /\
 Store.acc 8429%num y=[:: ~~is_zero (Store.acc 81261%num x) && RFJointWBEnable.allowed x].
Proof.
 move=> Live Fire. split;first exact (RFPortForwardDestCapture.RFPortForwardDestCapture.destination v w Fire).
 have V:=RFJointHazardClean.captured v w Live Fire.
 have W:=RFPortJointWenCapture.RFPortJointWenCapture.enable v w Fire.
 have Size:size (Store.acc 8275%num y) = 1 by rewrite W fit_uint_low size_low.
 have Gate:=RFJointWriteAtEX.gate (EdgeSnapshot.snapshot w) V Size.
 have Snap:=EdgeSnapshot.snapshot v.
 have Good:=EventPortCommit.EventPortCommit.from_capture Snap Fire.
 have Eq:=RFJointHazardData.data Snap Good.
 have Control:=RFJointWBEnable.enabled Snap.
 unfold lane_store in *.
 rewrite Gate W Control Eq. by case:(~~is_zero _ && _).
Qed.
End Step.
Print Assumptions captured.
End RFJointHazardPulse.
