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
Module RFJointLoadMapped.
Import ReferenceLoads.
(* Only C.LW and C.LWSP use the compressed offset routes. LD C.LD and
   C.LDSP use the full-width current bus. All six standard narrow forms
   use the actual immediate and source decode instead. *)
Definition other e u w past :=
 match past with
 | [::]=>False
 | d::older=>exists isa, let op:=RFLoadISAName.correct_reference_op isa in
   selected e u=Some (output op) /\
   (byte_kind op=None \/ op=RFJointLoadPair.key true \/ op=RFJointLoadPair.key false) /\
   RFJointLoadFlight.arrival op u w d older
 end.
Definition requests base rest effects :=
 RFJointLoadPolicy.combined (RFJoint.union base RFJointNarrow.request) other rest effects.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary lanes R.eval_module writes.
Theorem reduce base rest effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs -> RFJoint.proved effects ->
 RFJointRecognized.command choices inputs (requests base rest effects) ->
 RFJointDispatch.single choices inputs
   (RFJointLoadPolicy.combined (RFJoint.union base RFLoads.accepts) RFJointLoadIdle.load rest effects).
Proof.
 move=> Run Along Checked Source.
 apply RFJointLoadFlight.reduce.
 move=> start xs states u w x older tail Init Seq Log Valid Fire Own EX.
 have [Front Route]:=Source _ _ _ _ _ _ _ _ Init Seq Log Valid Fire Own EX.
 split;first exact Front.
 move=> lane row In Id Writer Select Hit Mode Prior.
 have [[PC|A]|[B|D]]:=Route lane row In Id Writer Select Hit Mode Prior.
 - by left;left.
 - left. right.
   have NZ:RFJointTicket.rd u (RFJointDestinationISA.format u)<>0
     by rewrite -Id; exact (RFJointTicket.nonzero lane In).
   unfold RFJointRecognized.fronts in Front. rewrite (introF eqP NZ) in Front.
   exact (RFJointNarrow.measured effects Checked choices inputs result start xs states u w x older tail lane
       Run Init Seq Log Valid Fire Own Hit NZ (proj2 Front) Prior (RFJointIdleHistory.always _ _ Along) A).
 - right. left. move:B=>[isa]. cbn zeta. move=>[Sel [_ Time]].
   exists isa. exact (conj Sel Time).
 - by right;right.
Qed.
Print Assumptions reduce.
End RFJointLoadMapped.
