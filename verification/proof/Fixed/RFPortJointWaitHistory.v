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
From NutFixed Require Import RFPortJointEntryHistory EventPortCommit RFPortJointLoadQuiet.
Module RFJointWaitHistory.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition live x:=is_zero (Store.acc 7680%num x)=false.
Definition held x:=is_zero (Store.acc 8924%num x)=true.
Lemma present {choices phase states st te} (snap:S.snapshot choices phase states st te):
 let x:=C.current_values st in is_zero (Store.acc 8856%num x)=false -> live x.
Proof.
 move=> x Fire. have En:=EventPortCommit.EventPortCommit.from_capture snap Fire.
 have L:=path_value snap _ _ _ _ EventPortCommit.EventPortCommit.entry.
 rewrite L in En. unfold live.
 apply (EventPortCommit.EventPortCommit.unfit (Fuint 1)). by rewrite En.
Qed.
Theorem one choices start xs states d p past :
 logged choices start xs states (d::p::past) -> live d ->
 held p -> RFJointLoadQuiet.blocked p /\ live p.
Proof.
 move=> Log Now Idle.
 have [q [s0 [i [w [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst d p. exact (RFJointEntryHistory.previous v w Idle Now).
Qed.
Theorem two choices start xs states d p q past :
 logged choices start xs states (d::p::q::past) ->
 is_zero (Store.acc 8856%num d)=false ->
 held p -> held q -> RFJointLoadQuiet.blocked p /\ RFJointLoadQuiet.blocked q.
Proof.
 move=> Log Fire A B.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 subst d.
 have [Stall Prior]:=one _ _ _ _ _ _ _ Log (present (RFStorage.snapshot v) Fire) A.
 exact (conj Stall (proj1 (one _ _ _ _ _ _ _ Old Prior B))).
Qed.
Print Assumptions two.
End RFJointWaitHistory.
