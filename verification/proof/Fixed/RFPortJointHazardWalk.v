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
Module RFJointHazardWalk.
Import RFJointGrant RFJointWaitHistory RFForwardHazard RFForwardLedger RFForwardOperands.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Lemma extend r issue newer y :
 (forall i,quiet i y) -> eligible r issue newer -> eligible r issue (y::newer).
Proof.
 move=> Q. unfold eligible. cbn zeta.
 case:(number r issue==0);first done.
 case:(ex r issue).
 - move=> [a [held [-> [All More]]]]. exists a,(y::held). split;first reflexivity.
   split;last exact More. by constructor.
 - case:(wb r issue);move=> [All More];split;try assumption;by constructor.
Qed.
Lemma bubble choices start xs states next x y past :
 logged choices start xs states (next::x::y::past) -> running x -> live x -> held y ->
 (forall i,quiet i x) /\ running y /\ live y.
Proof.
 move=> Log Run Live Idle.
 have [p [prev [a [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s1 [b [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [s0 [c [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 have [Stall Prior]:=one _ _ _ _ _ _ _ Tail Live Idle.
 split;last split;last exact Prior.
 - move=> i. split;first exact Run. unfold wrote.
   case E:(is_zero (Store.acc 8429%num x));first by rewrite andbF.
   subst x y. have Active:=RFJointWritePulse.next_commit wv uv Run E.
   have [Bad _]:=EventPortCommit.EventPortCommit.commit_capture v wv uv Active.
   by rewrite /RFJointLoadQuiet.blocked Bad in Stall.
 - subst x y. exact (RFJointHazardReset.issue v wv Live).
Qed.
(* Only the forwarding decision at the actual issue and its immediate successor. *)
Fixpoint boundary (r:bool) (x:Store.t) (older:seq Store.t) :=
 match older with
 | [::]=>True
 | issue::earlier=>if blank issue then boundary r issue earlier else eligible r issue [::x]
 end.
Lemma walk choices start r older : forall xs states next x,
 logged choices start xs states (next::x::older) -> running x -> live x ->
 boundary r x older -> granted r x older.
Proof.
 elim:older=> [|y past IH] xs states next x Log Run Live Local;first done.
 cbn [boundary] in Local. unfold granted. cbn [RFCSRIssue.issued waiting].
 unfold blank in Local |- *. case K:(is_zero (Store.acc 8924%num y)) in Local |- *;last exact Local.
 have [Q [R L]]:=bubble _ _ _ _ _ _ _ _ Log Run Live K.
 have [p [s1 [a [v [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Smaller:=IH _ _ x y Tail R L Local.
 unfold granted in Smaller. case:(RFCSRIssue.issued past)=>[owner|] in Smaller |- *;last done.
 exact (extend _ _ _ _ Q Smaller).
Qed.
Theorem derived choices start xs states u w x older r :
 logged choices start xs states (u::w::x::older) ->
 is_zero (Store.acc 11610%num u)=false ->
 boundary r x older -> granted r x older.
Proof.
 move=> Log Live Edge.
 have [p [prev [a [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s1 [b [wv [Mid [W _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [t [s0 [c [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u x. have [Fire _]:=EventPortCommit.EventPortCommit.commit_capture v wv uv Live.
 exact (walk _ _ r _ _ _ _ _ Tail (RFJointHazardReset.last v wv uv Live)
   (present (RFStorage.snapshot v) Fire) Edge).
Qed.
Print Assumptions derived.
End RFJointHazardWalk.
