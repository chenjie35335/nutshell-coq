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
Module RFJointGrantPolicy.
Import RFJointGrant.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp R.eval_module.
Definition permit p issue:=RFJointHazardEnable.source p true issue=true ->
 Store.acc 8367%num issue=from_nat 3 1 ->
 is_zero (Store.acc 76496%num issue)=true /\
 is_zero (Store.acc 76024%num issue)=true /\ is_zero (Store.acc 76021%num issue)=true.
Definition required p past:=if RFCSRIssue.issued past is Some issue then permit p issue else True.
Lemma alu s : Store.acc 8367%num s=from_nat 3 0 -> RFJointWBEnable.allowed s=true.
Proof. move=> U. rewrite /RFJointWBEnable.allowed U /RFJointWBEnable.qualifies. by case:(~~is_zero _ && is_zero _). Qed.
Lemma lsu s : Store.acc 8367%num s=from_nat 3 1 ->
 is_zero (Store.acc 76496%num s)=true ->
 is_zero (Store.acc 76024%num s)=true -> is_zero (Store.acc 76021%num s)=true ->
 RFJointWBEnable.allowed s=true.
Proof.
 move=> U P L S0. rewrite /RFJointWBEnable.allowed U /RFJointWBEnable.qualifies P L S0.
 by case:(~~is_zero _ && is_zero _).
Qed.
Lemma policy choices init start p past :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 forall xs states,logged choices start xs states past -> required p past -> RFJointInterlock.policy p past.
Proof.
 move=> Init. induction past as [|issue earlier IH];first done.
 move=> xs states Log. unfold required,RFJointInterlock.policy. cbn [RFCSRIssue.issued].
 have [q [s0 [j [v [Tail [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 case Capture:(is_zero (Store.acc 8924%num issue));first exact (IH _ _ Tail).
 move=> Fault Dep. subst issue.
 have [Width [_ Busy]]:=RFJointScoreHistory.prefix _ _ _ _ _ _ Init Tail _ _ _ v.
 have Fast:=RFJointScoreInterlock.permit (RFStorage.snapshot v) p Width Busy Capture Dep.
 split;first exact Fast. move/orP:Fast=>[/eqP ALU|/eqP MEM].
 - exact (alu _ ALU).
 - have [P [L S0]]:=Fault Dep MEM. exact (lsu _ MEM P L S0).
Qed.
Theorem derived choices init start xs states u w x older r :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 logged choices start xs states (u::w::x::older) ->
 is_zero (Store.acc 11610%num u)=false ->
 required r older -> granted r x older.
Proof.
 move=> Init Log Live Req.
 have [p [prev [a [uv [Tail _]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s1 [b [wv [Mid _]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [t [s0 [c [v [Old _]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 exact (RFJointInterlock.derived _ _ _ _ _ _ _ _ _ Log Live (policy _ _ _ r _ Init _ _ Old Req)).
Qed.
Print Assumptions derived.
End RFJointGrantPolicy.
