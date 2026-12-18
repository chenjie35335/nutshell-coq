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
From NutFixed Require Import RFPortForwardOperands RFPortForwardHazard RFPortForwardIssue RFPortForwardLedger RFPortForwardSchedule RFPortCSRHistory.
From NutFixed Require Import RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointDynamic RFPortJointCycle CSRPortRS1Prior.
From NutFixed Require Import RFPortJointGrant RFPortJointHazardReset RFPortJointWaitHistory
 RFPortJointLoadQuiet RFPortJointWritePulse EventPortCommit.
From NutFixed Require Import RFPortJointHazardWalk RFPortJointHazardLocal.
Module RFJointInterlock.
Import RFJointGrant RFJointWaitHistory RFForwardHazard RFJointHazardWalk.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition policy r past :=
 if RFCSRIssue.issued past is Some issue then RFJointHazardLocal.safe r issue else True.
Lemma adjacent choices start r older : forall xs states next x,
 logged choices start xs states (next::x::older) -> running x -> live x ->
 policy r older -> boundary r x older.
Proof.
 elim:older=> [|y past IH] xs states next x Log Run Live Local;first done.
 cbn [boundary]. unfold policy in Local. cbn [RFCSRIssue.issued] in Local.
 unfold blank. case K:(is_zero (Store.acc 8924%num y)) in Local |- *.
 - have [_ [R L]]:=bubble _ _ _ _ _ _ _ _ Log Run Live K.
   have [p [s1 [a [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   exact (IH _ _ x y Tail R L Local).
 - have [p [prev [a [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
   have [q [s1 [b [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have [t [s0 [c [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
   subst x y. exact (RFJointHazardLocal.step v wv r Live Run K Local).
Qed.
Theorem derived choices start xs states u w x older r :
 logged choices start xs states (u::w::x::older) ->
 is_zero (Store.acc 11610%num u)=false ->
 policy r older -> granted r x older.
Proof.
 move=> Log Live Edge. apply (RFJointHazardWalk.derived _ _ _ _ _ _ _ _ _ Log Live).
 have [p [prev [a [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s1 [b [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [t [s0 [c [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u x. have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v wv uv Live.
 exact (adjacent _ _ r _ _ _ _ _ Tail (RFJointHazardReset.last v wv uv Live)
   (present (RFStorage.snapshot v) Fire) Edge).
Qed.
Print Assumptions derived.
End RFJointInterlock.
