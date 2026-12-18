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
From NutFixed Require Import RFPortJointReads RFPortForwardBank ForwardNodes.
From NutFixed Require Import RFPortJointOperands RFPortJointCycle RFPortDivUnsigned RFPortMulMore RFPortIntegerEffects.
From NutFixed Require Import RFPortJointDividerRequest RFPortJointDividerFormat RFPortJointUnsignedOwner
 RFPortDivider RFPortDivUnsignedWord RFPortSignedDIV RFPortSignedREM RFPortSignedWord RFPortJointRegister.
From NutFixed Require Import RFPortJointDivide RFPortJointDividerClock RFPortJointMultiply RFPortJointRegisterHeld RFPortJointRegisterTags RFPortJointRegisterKind.
Module RFJointRegisterMDU.
Import RFJointRegisterHeld.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Definition window (older:seq Store.t) := exists s3 s2 s1 launch tail,
 older=s3::s2::s1::launch::tail /\ List.Forall held [::s3;s2;s1;launch].
Definition timing (out:VarOrder.T) (u d:Store.t) older:=
 (exists k, out=RFJointMultiply.output k /\ window older) \/
 (exists k start, out=RFJointDivide.output k /\
  RFJointDividerClock.clocks (d::older) (RFJointDivide.setup k u start) start 64%Z d older).
Lemma mult k :
 let out:=RFJointMultiply.output k in
 out \in RFJointRegisterKind.outputs /\
 RFJointRegisterTags.fu out = 2 /\ RFJointRegisterTags.op out=RFJointMultiply.tag k.
Proof. destruct k as [| |[]];vm_compute;repeat split;reflexivity. Qed.
Lemma div k :
 let out:=RFJointDivide.output k in
 out \in RFJointRegisterKind.outputs /\
 RFJointRegisterTags.fu out = 2 /\ RFJointRegisterTags.op out=RFJointDivide.tag k.
Proof. destruct k as [| |[]|[]|[]];vm_compute;repeat split;reflexivity. Qed.
Lemma known out u d older: timing out u d older -> out \in RFJointRegisterKind.outputs.
Proof. case=>[[k [-> _]]|[k [n [-> _]]]];[exact (proj1 (mult k))|exact (proj1 (div k))]. Qed.
Section Apply.
Variables (e:ReferenceLayout.entry) (u w d:Store.t) (older:seq Store.t).
Hypothesis Own:RFCommit.owner (d::older)=Some d.
Hypothesis Hit:wrote (index e) w=true.
Hypothesis Both:forall newer x tail, d::older=newer++x::tail ->
 List.Forall held (behead (newer++[::x])) ->
 forall r, RFJointOperands.issued r u w newer x tail.
Hypothesis Kept:forall newer x tail, d::older=newer++x::tail ->
 List.Forall held (behead (newer++[::x])) ->
 Store.acc 76045%num x=Store.acc 76045%num d.
Theorem verified out :
 timing out u d older -> selected e u=Some out ->
 Store.acc 8279%num w=from_nat 3 (RFJointRegisterTags.fu out) ->
 Store.acc 76045%num d=from_nat 7 (RFJointRegisterTags.op out) ->
 RFJointDivide.combined e u w (d::older).
Proof.
 move=> [[k [-> [s3 [s2 [s1 [x [tail [Eq Stops]]]]]]]]|[k [start [-> Time]]]] Sel Unit Tag.
 - have [_ [FU T]]:=mult k. rewrite FU in Unit. rewrite T in Tag.
   have P:d::older=[::d;s3;s2;s1]++x::tail by rewrite Eq.
   have Earlier:=Kept _ _ _ P Stops.
   have Pair:=Both _ _ _ P Stops.
   left. right. exact (RFJointMultiply.commit _ _ _ _ k d [::] s3 s2 s1 x tail Sel Hit
      (f_equal (cons d) Eq) Own Unit Tag (Logic.eq_trans Earlier Tag) Pair).
 - have [_ [FU T]]:=div k. rewrite FU in Unit. rewrite T in Tag.
   have Born:forall x tail,RFJointDividerClock.start_event (d::older) x tail ->
      RFJointDividerRequest.request (RFJointDivide.tag k) u w (d::older) x tail.
   { move=> x tail [Fire [newer [P Stops]]].
     split;first exact Fire. split;first exact (Logic.eq_trans (Kept _ _ _ P Stops) Tag).
     exists newer. exact (conj P (Both _ _ _ P Stops)). }
   right. exact (RFJointDivide.commit _ _ _ _ k d [::] older start Sel Hit Logic.eq_refl Own Unit Tag
      (RFJointDividerClock.reconstruct _ _ _ _ _ _ Born _ _ _ Time)).
Qed.
End Apply.
Print Assumptions verified.
End RFJointRegisterMDU.
