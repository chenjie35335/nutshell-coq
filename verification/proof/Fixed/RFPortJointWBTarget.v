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
From NutFixed Require PCPortQueue RFPortJointWBQueueRead RFPortJointWBQueuePush RFPortJointWBQueueStep.
From NutFixed Require Import ForwardNodes RFPortJointWBPacket RFPortJointPCOrigin RFPortJointWBPins RFPortJointWBEnable RFPortJointTicket.
Module RFJointWBTarget.
Module T:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition commit (x pkt:Store.t):=
 ~~is_zero (RFJointWBPins.writes pkt) && RFJointWBEnable.allowed x.
Definition actual_rd pkt:=to_nat (RFJointWBPins.rd pkt).
Definition target x pkt:= if commit x pkt then actual_rd pkt else 0.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module.
Lemma fitted pkt:C.fit (Fuint 5) (RFJointWBPins.rd pkt)=RFJointWBPins.rd pkt.
Proof.
 unfold RFJointWBPins.rd. case: (ForwardNodes.CSRRead.enabled _ _);first exact (T.fit_idempotent _ _).
 exact (T.fit_at_width _ _ (size_extract 11 7 _)).
Qed.
Lemma outcome {choices phase states state te} (snap:S.snapshot choices phase states state te) x:
 Store.acc 8363%num x=C.fit (Fuint 1) (Store.acc 3343%num (C.current_values state)) ->
 Store.acc 8419%num x=C.fit (Fuint 5) (Store.acc 3342%num (C.current_values state)) ->
 Store.acc 8872%num x=[:: ~~is_zero (Store.acc 8363%num x) && RFJointWBEnable.allowed x] ->
 RFJointTicket.write_target x=target x (C.current_values state).
Proof.
 move=> E D Pulse.
 rewrite (RFJointWBPins.intent snap) in E.
 have Fit:C.fit (Fuint 1) (RFJointWBPins.writes (C.current_values state))=RFJointWBPins.writes (C.current_values state)
   :=T.fit_at_width _ _ (size_extract 2 2 _).
 rewrite Fit in E. rewrite /RFJointTicket.write_target Pulse E /target /commit.
 case W:(~~is_zero (RFJointWBPins.writes (C.current_values state))); last reflexivity.
 rewrite (RFJointWBPins.written snap W) fitted in D. rewrite D.
 by case:(RFJointWBEnable.allowed x).
Qed.
Theorem actual choices initial xs states x past issue f pkt n src :
 logged choices initial xs states (x::past) ->
 RFJointPCOrigin.packet past issue f pkt n src ->
 RFJointTicket.write_target x=target x pkt.
Proof.
 move=> Log Origin. have [En Dst]:=RFJointWBPacket.captured _ _ _ _ _ _ _ _ _ _ _ Log Origin.
 have [_ [Push _]]:=Origin.
 have [prefix [prev [i [v [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [phase [st [te [ss [snap Same]]]]]:=RFCSRInstruction.logged_snap choices initial _ _
  (RFCSRInstruction.issued _ _ _ _ Push) _ _ Tail.
 subst pkt x. exact (outcome snap _ En Dst (RFJointWBEnable.enabled (RFStorage.snapshot v))).
Qed.
Print Assumptions actual.
End RFJointWBTarget.
