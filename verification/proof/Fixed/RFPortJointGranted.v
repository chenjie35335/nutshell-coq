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
From NutFixed Require Import RFPortJointInterlock RFPortJointScoreHistory
 RFPortJointScoreInterlock RFPortJointHazardEnable RFPortJointHazardFlags RFPortJointWBEnable.
From NutFixed Require Import RFPortJointGrantPolicy RFPortJointHazardFire RFPortJointHazardClean RFPortJointHazardClear
 RFPortJointHazardRedirect RFPortJointHazardFault RFPortJointHazardCommit CSRPortData RFPortJointHazardLocal.
Module RFJointGranted.
Import RFJointGrant RFJointWaitHistory RFJointHazardWalk RFJointGrantPolicy.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma adjacent choices start r older : forall xs states next x,
 logged choices start xs states (next::x::older) -> RFForwardHazard.running x -> live x ->
 is_zero (Store.acc 8920%num x)=true -> required r older.
Proof.
 elim:older=> [|y past IH] xs states next x Log Run Live Clear;first done.
 unfold required. cbn [RFCSRIssue.issued].
 have [p [prev [a [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s1 [b [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [t [s0 [c [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst x y.
 have [_ [_ Prev]]:=RFJointHazardClean.clean v wv Live.
 case K:(is_zero (Store.acc 8924%num (lane_store v))).
 - have [_ [R L]]:=bubble _ _ _ _ _ _ _ _ Log Run Live K.
   exact (IH _ _ _ _ Tail R L Prev).
 - move=> Dep _.
   have Snap:=RFStorage.snapshot v.
   have Hit:=RFJointHazardFire.transfer Snap K (RFJointHazardLocal.active _ _ Dep).
   have Block:=RFJointHazardClear.blocked v wv Live Hit Clear.
   have Off:CSRPortData.CSRPortData.active (lane_store v) 77895%num=false.
   { case E:(CSRPortData.CSRPortData.active _ _);last reflexivity.
     exfalso. exact (Block (RFJointHazardRedirect.raised Snap E)). }
   have Valid:=EventPortCommit.EventPortCommit.csr_valid Snap Prev Hit.
   apply (RFJointHazardFault.finish Snap);last exact Off.
   by rewrite /CSRPortData.CSRPortData.active Valid.
Qed.
Theorem actual choices init start xs states u w x older r :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (u::w::x::older) ->
 is_zero (Store.acc 11610%num u)=false -> granted r x older.
Proof.
 move=> Init Log Live. apply (RFJointGrantPolicy.derived _ _ _ _ _ _ _ _ _ _ Init Log Live).
 have [p [prev [a [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s1 [b [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [t [s0 [c [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u x. have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v wv uv Live.
 exact (adjacent _ _ r _ _ _ _ _ Tail (RFJointHazardReset.last v wv uv Live)
   (present (RFStorage.snapshot v) Fire) (RFJointHazardCommit.clear v wv uv Live)).
Qed.
Print Assumptions actual.
End RFJointGranted.
