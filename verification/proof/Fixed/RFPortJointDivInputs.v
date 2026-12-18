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
From NutFixed Require Import RFPortJointDivLedger RFPortJointDivCount.
Module RFJointDivInputs.
Import RFJointDividerRequest RFJointDivLedger.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes.
Lemma read (rule:RFJoint.rule) (Checked:RFJoint.proved rule) choices init start xs final u w past t :
 R.eval_module choices F.Initial 1 [::lo_module_0] 0%num [::] [::] init true=Some start ->
 RFObservation.logged choices start xs final (u::w::past) ->
 RFJointCycle.all_before rule (w::past) -> List.In t DUTDivideControl.tags ->
 forall x tail newer,Store.acc 76045%num x=from_nat 7 t -> past=newer++x::tail ->
 (forall r,RFJointOperands.issued r u w newer x tail) -> inputs t u x.
Proof.
 move=>Init Log Earlier Tag x tail newer Code Eq Both. subst past.
 have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::tail) Logic.eq_refl.
 have [px [sx [ix [v [_ [X _]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Take r:=RFJointOperands.operand _ Checked choices init start xs final u w newer x tail true r
    Init Log Earlier (Both r).
 have Left:Store.acc 30773%num u=Store.acc 76047%num x:=Take false.
 have Right:Store.acc 50550%num u=Store.acc 76046%num x:=Take true.
 subst x. unfold inputs,lhs,rhs. rewrite Left Right.
 exact (conj (RFJointDividerFormat.selected v false _ Tag Code) (RFJointDividerFormat.selected v true _ Tag Code)).
Qed.
Section History.
Variables (a b c:Store.t) (tail:seq Store.t).
Theorem clock n d past:
 timeline a b c tail n d past ->
 forall entire (setup:Store.t->Prop) start,RFJointDividerClock.start_event entire a tail -> setup c ->
 start=RFJointDivCount.count c ->
 RFJointDividerClock.clocks entire setup start n d past.
Proof.
 move=> Trace. induction Trace as [y Start Log Keep S A W|i x y past T IH Hold Control N].
 - move=> entire setup m Fire Shift Eq. subst m.
   apply RFJointDividerClock.align;last exact Shift.
   apply RFJointDividerClock.retained.
   + exact (RFJointDividerClock.raised entire a b tail Fire).
   + by rewrite (proj1 Log).
 - move=> entire setup m Fire Shift Eq.
   exact (RFJointDividerClock.advance _ _ _ _ _ _ _ (IH _ _ _ Fire Shift Eq) Control N).
Qed.
End History.
Lemma archive d older a b c tail:
 timeline a b c tail 64%Z d older ->
 exists steps, older=steps++c::b::a::tail /\
 List.Forall RFJointRegisterHeld.held (steps++[::c;b;a]) /\
 RFJointDividerClock.start_event (d::older) a tail.
Proof.
 move=> H. have [steps [Eq [Held [Born _]]]]:=source _ _ _ _ _ _ _ H.
 exists steps. split;first exact Eq. split;first exact Held. split;first by rewrite (proj1 Born).
 exists (d::steps++[::c;b]). split;first by rewrite Eq /= -catA.
 change (List.Forall RFJointRegisterHeld.held ((steps++[::c;b])++[::a])).
 by rewrite -catA.
Qed.
Print Assumptions read.
Print Assumptions clock.
Print Assumptions archive.
End RFJointDivInputs.
