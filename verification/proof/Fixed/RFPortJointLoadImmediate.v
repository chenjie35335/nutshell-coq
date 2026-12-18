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
From NutFixed Require Import RFPortJointReadRows RFPortLoadReference.
From NutFixed Require Import RFPortJointReadSource RFPortLoadHistoryOffset RFPortJointImmFlag
 RFPortJointImmValue RFPortJointSignature.
Module RFJointLoadImmediate.
Import RFJointSignature.
Definition tag op k := RFJointReadRows.gate op==gate k.
Lemma row op : 4<=RFLoadOffset.idx op -> has (tag op) columns /\
 RFJointImmFlag.sign (RFJointReadRows.gate op)<>None.
Proof. destruct op;vm_compute;intuition discriminate. Qed.
Lemma find op xs : has (tag op) xs -> exists k,List.In k xs /\ RFJointReadRows.gate op=gate k.
Proof.
 elim:xs=>[|a rest IH];first discriminate.
 move/orP=>[/eqP E|Tail].
 - exists a. split;first by left. exact E.
 - have [k [K T]]:=IH Tail. exists k. split;first by right. exact T.
Qed.
Local Opaque columns.
Theorem active {choices phase states st te} (snap:S.snapshot choices phase states st te) e op :
 let s:=C.current_values st in
 selected e s=Some (ReferenceLoads.output op) -> 4<=RFLoadOffset.idx op ->
 RFJointImmValue.active s.
Proof.
 move=> s Chosen Wide. have [Live [Pulse _]]:=RFJointReadSource.source _ _ _ Chosen.
 have [One Sig]:=row op Wide.
 have [k [K Id]]:=find _ _ One. rewrite Id in Pulse Sig.
 exact (RFJointImmFlag.active snap k K Pulse Live Sig).
Qed.
Print Assumptions active.
End RFJointLoadImmediate.
