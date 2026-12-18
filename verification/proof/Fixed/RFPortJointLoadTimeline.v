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
From NutFixed Require Import RFPortJointBus RFPortJointCycle RFPortJointActive.
From NutFixed Require Import RFPortJointTicket RFPortJointWindow.
From NutFixed Require Import RFPortJointDispatch RFPortJointDestination RFPortJointSignatureOne RFPortJointSignatureWinner.
From NutFixed Require Import RFPortJointWBResolution RFPortJointSignaturePort RFPortJointDestinationISA.
From NutFixed Require Import RFPortJointRecognized RFPortJointLoadSlot RFPortJointLoadQuiet
 RFPortJointLoadPolicy RFPortLoadReference RFPortLoadISAName.
From NutFixed Require Import RFPortJointLoadPair RFPortJointLoadIdle RFPortJointIdleHistory RFPortJointLoadFlight RFPortJointNarrow RFPortLoadEffects.
From NutFixed Require Import RFPortJointLoadTime RFPortJointLoadClock RFPortJointGrant RFPortJointWaitHistory
 RFPortJointLoadWindow RFPortJointLoadLedger RFPortJointLoadPulse RFPortJointLoadDispatch RFPortJointLoadIssue
 RFPortJointLoadMapped.
From NutFixed Require Import RFPortJointPipeHistory.
Module RFJointLoadTimeline.
Import ReferenceLoads RFJointWaitHistory RFJointLoadClock RFJointLoadPulse RFJointLoadLedger.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
(* Only the classification of the response and capacity balance remain.
   The cycle of the physical transfer is a conclusion of LoadTime.actual. *)
Definition receive s past :=
 is_zero (Store.acc 13%num s)=false /\
 (buffered past=true -> release s=true) /\
 (release s=true -> buffered past=true).
Lemma grant s p ys:
 receive s (p::ys) -> fresh s -> RFJointLoadWindow.accepted s (p::ys).
Proof.
 move=> [Read Balance] Transfer.
 split;first discriminate. split;last exact Balance.
 unfold fresh in Transfer. by rewrite /response /RFJointPipeHistory.high Transfer Read.
Qed.
Definition timing op u w d older :=
 match byte_kind op with
 | Some _ => exists sent before ys, older=sent::before::ys /\ receive sent (before::ys) /\
     held sent /\ held before /\
     ((RFJointLoadIssue.normal op /\ RFJointGrant.granted false d older) \/
      ((op=RFJointLoadPair.key true \/ op=RFJointLoadPair.key false) /\
        RFJointLoadDispatch.address_inputs op u w d sent (before::ys)))
 | None => exists before ys,older=before::ys /\ receive d (before::ys) /\ held before
 end.
Definition load e u w past :=
 match past with
 | [::]=>False
 | d::older=>exists isa,let op:=RFLoadISAName.correct_reference_op isa in
    selected e u=Some (output op) /\ timing op u w d older
 end.
Lemma timed_load choices inputs start xs states u w d older rest e :
 lo_assumptions_along choices inputs ->
 ProtocolRun.initial_run choices inputs start ->
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=xs++rest ->
 logged choices start xs states (u::w::d::older) ->
 RFJointActive.valid u -> RFJointActive.fired d ->
 RFJointTicket.rd u (RFJointDestinationISA.format u)<>0 ->
 RFJointRecognized.fronts u d older ->
 load e u w (d::older) ->
 RFJointNarrow.request e u w (d::older) \/ RFJointLoadMapped.other e u w (d::older).
Proof.
 move=> Along Init Seq Log Valid Fire NZ Front [isa]. cbn zeta.
 set op:=RFLoadISAName.correct_reference_op isa. move=>[Sel Time].
 unfold timing in Time.
 case Kind:(byte_kind op)=>[k|] in Time.
 - have [sent [pre [ys [E [Rec [A [B Route]]]]]]]:=Time. subst older.
   have Seen:=RFJointLoadTime.actual _ _ _ _ _ _ _ _ _ _ _ e op Along Init Seq Log Valid Fire NZ Front Sel.
   rewrite /timed Kind in Seen. have G:=grant _ _ _ Rec Seen.
   case:Route=>[[Normal Hazard]|[Short Inputs]].
   + left. exists op. split;first exact Sel. split;first exact Normal.
     split;first by exists k. exists sent,pre,ys.
     exact (conj Logic.eq_refl (conj G (conj A (conj B Hazard)))).
   + right. exists isa. split;first exact Sel. split;first by right.
     change (RFJointLoadFlight.arrival op u w d (sent::pre::ys)).
     rewrite /RFJointLoadFlight.arrival Kind. exists sent,pre,ys.
     exact (conj Logic.eq_refl (conj G (conj A (conj B Inputs)))).
 - have [pre [ys [E [Rec Hold]]]]:=Time. subst older.
   have Seen:=RFJointLoadTime.actual _ _ _ _ _ _ _ _ _ _ _ e op Along Init Seq Log Valid Fire NZ Front Sel.
   rewrite /timed Kind in Seen. right. exists isa. split;first exact Sel. split;first by left.
   change (RFJointLoadFlight.arrival op u w d (pre::ys)).
   rewrite /RFJointLoadFlight.arrival Kind. exists pre,ys.
   exact (conj Logic.eq_refl (conj (grant _ _ _ Rec Seen) Hold)).
Qed.
Theorem reduce base rest effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs -> RFJoint.proved effects ->
 RFJointRecognized.command choices inputs (RFJointLoadPolicy.combined base load rest effects) ->
 RFJointDispatch.single choices inputs
   (RFJointLoadPolicy.combined (RFJoint.union base RFLoads.accepts) RFJointLoadIdle.load rest effects).
Proof.
 move=> Run Along Checked Source.
 apply (RFJointLoadMapped.reduce base rest effects _ _ _ Run Along Checked).
 move=> start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [Front Route]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 split;first exact Front.
 move=> lane row In Id Writer Select Hit Mode Prior.
 have [PC|[L|Other]]:=Route lane row In Id Writer Select Hit Mode Prior.
 - by left;left.
 - have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
     by rewrite -Id; exact (RFJointTicket.nonzero lane In).
   have [A|B]:=timed_load _ _ _ _ _ _ _ _ _ _ lane Along Init Seq Log Valid Fire NZ Front L.
   + by left;right.
   + by right;left.
 - by right;right.
Qed.
Print Assumptions reduce.
End RFJointLoadTimeline.
