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
From NutFixed Require Import RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDynamic RFPortJointOperands RFPortJointImmOwner RFPortJointLoadIssue
 RFPortLoadHistoryOwner RFPortLoadHistoryControl RFPortLoadHistoryBuffered RFPortLoadHistoryOffset RFPortLoadReference RFPortLoadISAName RFPortLoadEffects.
From NutFixed Require Import RFPortJointLoadPair RFPortJointLiteral RFPortJointFormatOwner RFPortJointFormat
 RFPortJointCycle RFPortLoadHistoryLow RFPortLoadHistoryIssue RFPortJointLoads.
From NutFixed Require Import RFPortJointReadAlign RFPortJointLoadCW RFPortJointLoadWindow RFPortJointUnitCapture RFPortJointThree RFPortJointActive.
From NutFixed Require Import RFPortJointLoadDispatch RFPortJointLoadPolicy RFPortJointWindow RFPortJointDispatch RFPortJointBus.
From NutFixed Require Import RFPortJointRelease RFPortJointLoadPulse RFPortJointLoadIdle.

From NutFixed Require Import RFPortJointLoadQuiet RFPortJointWaitHistory RFPortJointLoadRoute RFPortJointRecognized.
Module RFJointLoadFlight.
Import ReferenceLoads RFJointLoadWindow RFJointWaitHistory.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition arrival op u w d older :=
 match byte_kind op with
 | Some _ => exists sent before xs, older=sent::before::xs /\ accepted sent (before::xs) /\ held sent /\ held before /\ RFJointLoadDispatch.address_inputs op u w d sent (before::xs)
 | None => exists before xs,older=before::xs /\ accepted d (before::xs) /\ held before
 end.
Definition load e u w past :=
 match past with
 | [::]=>False
 | d::older=>exists isa, let op:=RFLoadISAName.correct_reference_op isa in
   selected e u=Some (output op) /\ arrival op u w d older
 end.
Lemma recover choices start xs states u w d older op :
 logged choices start xs states (u::w::d::older) ->
 RFJointActive.fired d -> arrival op u w d older -> RFJointLoadQuiet.arrival op u w d older.
Proof.
 move=> Log Fire.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 unfold arrival,RFJointLoadQuiet.arrival.
 case:(byte_kind op) => [k|].
 - move=> [sent [pre [ys [E [Grant [A [B Address]]]]]]]. subst older.
   have [X Y]:=two _ _ _ _ _ _ _ _ Mid Fire A B.
   exists sent,pre,ys. exact (conj Logic.eq_refl (conj Grant (conj X (conj Y Address)))).
 - move=> [pre [ys [E [Grant Hold]]]]. subst older.
   have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
   subst d. have [Block _]:=one _ _ _ _ _ _ _ Mid (present (RFStorage.snapshot v) Fire) Hold.
   exists pre,ys. exact (conj Logic.eq_refl (conj Grant Block)).
Qed.
Theorem reduce base rest effects choices inputs :
 RFJointRecognized.command choices inputs (RFJointLoadPolicy.combined base load rest effects) ->
 RFJointDispatch.single choices inputs (RFJointLoadPolicy.combined base RFJointLoadIdle.load rest effects).
Proof.
 move=> Source. apply RFJointLoadQuiet.reduce. apply RFJointLoadRoute.reduce.
 move=> start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [Front Route]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 split;first exact Front.
 move=> lane row In Id Writer Select Hit Mode Prior.
 have [A|[B|D]]:=Route lane row In Id Writer Select Hit Mode Prior.
 - by left.
 - right. left. move:B=>[isa]. cbn zeta. move=>[Sel Time].
   exists isa. split;first exact Sel.
   exact (recover _ _ _ _ _ _ _ _ _ Log Fire Time).
 - by right;right.
Qed.
Print Assumptions reduce.
End RFJointLoadFlight.
