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
Module RFJointLoadQuiet.
Import ReferenceLoads RFWriteback RFLaneEvent RFCommit RFCapture RFJointLoadWindow
 LoRunPrefixSamples.LoRunPrefixSamples RFJointLoadDispatch.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition blocked x:=is_zero (Store.acc 8856%num x)=true.
Lemma stall choices start xs states u w d older:
 logged choices start xs states (u::w::d::older) -> blocked d ->
 RFJointLoadPulse.release u=false.
Proof.
 move=> Log Block.
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [r [prev [k [v [Old [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Mid.
 subst u d. exact (RFJointRelease.stalled v wv uv Block).
Qed.
Definition arrival op u w d older :=
 match byte_kind op with
 | Some _ => exists sent before xs, older=sent::before::xs /\ accepted sent (before::xs) /\
     blocked sent /\ blocked before /\ address_inputs op u w d sent (before::xs)
 | None => exists before xs,older=before::xs /\ accepted d (before::xs) /\ blocked before
 end.
Definition load e u w past :=
 match past with
 | [::]=>False
 | d::older=>exists isa, let op:=RFLoadISAName.correct_reference_op isa in
   selected e u=Some (output op) /\ Store.acc 8367%num d=from_nat 3 (code LsuLane) /\
   Store.acc 8366%num d=RFLoadControl.tagbits op /\ arrival op u w d older
 end.
Lemma recover choices start xs states u w d older e :
 logged choices start xs states (u::w::d::older) ->
 load e u w (d::older) -> RFJointLoadIdle.load e u w (d::older).
Proof.
 move=> Log [isa]. cbn zeta. move=> [Sel [Unit [Tag Arr]]].
 have [p [s1 [i [uv [Tail [U _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have [q [s0 [j [wv [Mid [W0 _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 exists isa. cbn zeta. split;first exact Sel. split;first exact Unit. split;first exact Tag.
 unfold arrival in Arr. unfold RFJointLoadIdle.arrival.
 case:(byte_kind _) => [k|] in Arr |- *.
 - move:Arr=>[sent [pre [ys [E [Grant [A [B Address]]]]]]]. subst older.
   exists sent,(pre::ys). split;first reflexivity. split;first exact Grant. split;last exact Address.
   constructor;first exact (stall _ _ _ _ _ _ _ _ Tail A).
   constructor;first exact (stall _ _ _ _ _ _ _ _ Mid B). constructor.
 - move:Arr=>[pre [ys [E [Grant Block]]]]. subst older. split;first exact Grant.
   constructor;first exact (stall _ _ _ _ _ _ _ _ Tail Block). constructor.
Qed.
Theorem reduce base rest effects choices inputs :
 RFJointDispatch.single choices inputs (RFJointLoadPolicy.combined base load rest effects) ->
 RFJointDispatch.single choices inputs (RFJointLoadPolicy.combined base RFJointLoadIdle.load rest effects).
Proof.
 move=> Ledger start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [f [Common Route]]:=Ledger _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 exists f. split;first exact Common.
 move=> lane In Index Hit Mode Prior.
 have [A|[B|C]]:=Route lane In Index Hit Mode Prior.
 - by left.
 - right. left. exact (recover _ _ _ _ _ _ _ _ _ Log B).
 - by right;right.
Qed.
Print Assumptions reduce.
End RFJointLoadQuiet.
