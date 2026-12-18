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
From NutFixed Require Import RFPortJointLoadTimeline RFPortJointLoadLocks RFPortJointClearHistory RFPortLoadHistoryControl.
Module RFJointPaced.
Import ReferenceLoads RFJointLoadTimeline.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Definition timing op u w d older :=
 match byte_kind op with
 | Some _ => exists sent before ys, older=sent::before::ys /\ receive sent (before::ys) /\
     ((RFJointLoadIssue.normal op /\ RFJointGrant.granted false d older) \/
      ((op=RFJointLoadPair.key true \/ op=RFJointLoadPair.key false) /\
        RFJointLoadDispatch.address_inputs op u w d sent (before::ys)))
 | None => exists before ys,older=before::ys /\ receive d (before::ys)
 end.
Definition load e u w past :=
 match past with
 | [::]=>False
 | d::older=>exists isa,let op:=RFLoadISAName.correct_reference_op isa in
    selected e u=Some (output op) /\ timing op u w d older
 end.
Theorem reduce base rest effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs -> RFJoint.proved effects ->
 (forall start,ProtocolRun.initial_run choices inputs start -> RFJointClearHistory.page_ok choices inputs start) ->
 RFJointRecognized.command choices inputs (RFJointLoadPolicy.combined base load rest effects) ->
 RFJointDispatch.single choices inputs
   (RFJointLoadPolicy.combined (RFJoint.union base RFLoads.accepts) RFJointLoadIdle.load rest effects).
Proof.
 move=> Run Along Checked Page Source.
 apply (RFJointLoadTimeline.reduce base rest effects _ _ _ Run Along Checked).
 move=> start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [Front Route]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 split;first exact Front.
 move=> lane row In Id Writer Select Hit Mode Prior.
 have [PC|[L|Other]]:=Route lane row In Id Writer Select Hit Mode Prior.
 - by left.
 - have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
     by rewrite -Id; exact (RFJointTicket.nonzero lane In).
   right. left. move:L=>[isa]. cbn zeta. move=>[Sel Time].
   exists isa. split;first exact Sel.
   set op:=RFLoadISAName.correct_reference_op isa in Time Sel |- *.
   unfold timing in Time. unfold RFJointLoadTimeline.timing.
   case Kind:(byte_kind op)=>[k|] in Time |- *.
   + have [sent [pre [ys [E [Rec Address]]]]]:=Time. subst older.
     have [A B]:=RFJointLoadLocks.actual _ _ _ _ _ _ _ _ _ _ _ lane op
         Along Init (Page _ Init) Seq Log Valid Fire NZ Front Sel.
     have Short:RFLoadControl.narrow op=true by rewrite /RFLoadControl.narrow Kind.
     exists sent,pre,ys.
     exact (conj Logic.eq_refl (conj Rec (conj A (conj (B pre ys Logic.eq_refl Short) Address)))).
   + have [pre [ys [E Rec]]]:=Time. subst older.
     have [A _]:=RFJointLoadLocks.actual _ _ _ _ _ _ _ _ _ _ _ lane op
         Along Init (Page _ Init) Seq Log Valid Fire NZ Front Sel.
     exists pre,ys. exact (conj Logic.eq_refl (conj Rec A)).
 - by right;right.
Qed.
Print Assumptions reduce.
End RFJointPaced.
