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
From NutFixed Require Import RFPortShift RFPortCompare RFPortJointMultiply.
From NutFixed Require Import RFPortJointDynamic RFPortJointMixed RFPortJointWordReads RFPortJointRegister
 RFPortJointImmOwner RFPortALUWord RFPortJointRouted.
From NutFixed Require Import RFPortJointFormatOwner RFPortJointLiteral RFPortJointShift6 RFPortJointFormat
 RFPortJointI RFPortJointWide RFPortJointMixed RFPortCLUIEffect RFPortShift.
Module RFJointImmediateOps.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Definition rules:=RFJoint.union RFJointWide.rules (RFJoint.union RFJointShift6.accepts RFCLUI.accepts).
Theorem valid:RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFJointWide.checked (RFJoint.combine _ _ RFJointShift6.checked RFCLUI.checked)). Qed.
Inductive operation u : VarOrder.T -> nat -> RFJointRouted.origin -> RFJointFormat.code -> Prop :=
 | direct f a k : List.In f RFArithmetic.families -> RFALU.alu (RFArithmetic.op f) -> RFArithmetic.left f=RFJointRouted.sink a ->
   RFJointLiteral.selected u k (RFArithmetic.right f) -> operation u (RFArithmetic.out f) (RFALU.function (RFArithmetic.op f)) a k
 | via_alias f a k : List.In f RFArithmetic.families -> RFALU.alu (RFArithmetic.op f) -> RFArithmetic.left f=RFJointRouted.sink a ->
   RFArithmetic.right f=74839%num -> RFArithmetic.right_alias f=52564%num -> RFJointLiteral.selected u k 52564%num ->
   operation u (RFArithmetic.out f) (RFALU.function (RFArithmetic.op f)) a k
 | word k a fmt: RFALUWord.left k=RFJointRouted.sink a -> RFJointLiteral.selected u fmt (RFALUWord.right k) -> operation u (RFALUWord.output k) (RFALUWord.tag k) a fmt
 | shift k a: RFShift.left k=RFJointRouted.sink a -> RFShift.right k=52564%num -> RFJointLiteral.shift u ->
   operation u (RFShift.output k) (RFShift.tag k) a RFJointFormat.LI
 | clui: operation u 55970%num 64 RFJointRouted.Zero RFJointFormat.UI.
Inductive accepts e u w past : Prop :=
 | commit sink fn a k x newer older :
   operation u sink fn a k -> selected e u=Some sink -> wrote (index e) w=true ->
   past=newer++x::older -> owner past=Some x ->
   Store.acc 8279%num w=from_nat 3 0 -> Store.acc 76115%num x=from_nat 7 fn ->
   RFJointRouted.issued a false u w newer x older -> RFJointFormatOwner.source k u older -> accepts e u w past.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes RFArithmetic.families.
Theorem policy:RFJointDynamic.realizes accepts rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e
   [sink fn a k x newer older K Sel Hit Hist Own FU Code Register Immediate].
 subst past.
 have Left:Store.acc (RFJointRouted.sink a) u=Store.acc 76117%num x:=
   RFJointMixed.operand _ Valid _ _ _ _ _ _ _ _ _ _ a false Init Log Earlier Register.
 have [Right _]:=RFJointFormatOwner.actual _ _ _ _ _ _ _ _ _ _ _ Init Log Immediate.
 have Size:=RFJointFormatOwner.size_word _ _ _ Immediate.
 have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
 have [px [sx [ix [v [_ [_ [stx [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [pp [sp [ip [u1 [_ [_ [stp [te1 [Snap1 Eq1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Fit:C.fit (Fuint 64) (Store.acc 76117%num x)=Store.acc 76117%num x.
 { have H:=RFJointOperands.value Snap false false. cbn zeta in H. rewrite Eq in H.
   change (Store.acc 76117%num x=low 64 (Store.acc 8356%num x)) in H.
   by rewrite H RFJointOperands.T.fit_uint_low low_low. }
 have RF:C.fit (Fuint 64) (Store.acc 76116%num x)=Store.acc 76116%num x
   by rewrite Right (RFJointOperands.T.fit_at_width _ _ (RFJointFormat.width _ _)).
 have Actual fmt id:RFJointLiteral.selected u fmt id -> Store.acc id u=RFJointFormat.value fmt (Store.acc 19145%num u).
 { move=> Lit. have H:=RFJointLiteral.actual Snap1 fmt id ltac:(by rewrite Eq1) ltac:(by rewrite Eq1). by rewrite Eq1 in H. }
 have Zero : (RFJointRouted.sink a = 11599%num) -> Store.acc 76117%num x=zeros 64.
 { move=> Z. have Exec:=RFJointOperands.execution _ _ _ _ _ Log.
   have [st0 [Root [_ Trace]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
   rewrite (S.root Snap1) in Root. have E:=Some_inj Root. subst st0.
   have H:=proj2 (RFJointReads.zero _ _ _ _ _ _ Init Trace) (RFJointOperands.samples _ _ _ _ _ _ Log).
   rewrite -Left Z -Eq1. exact H. }
 destruct K as [f a k Member Alu Src Lit|f a k Member Alu Src R1 R2 Lit|z a k Src Lit|z a Src R1 Lit|].
 - left. left. apply RFJointMultiply.inject. apply (RFJoint.alu _ _ _ _ f x Member Alu Sel Hit Own FU Code).
   + rewrite Src. exact (RFJointRegister.fitted _ _ _ _ Left Fit).
   + have V:Store.acc (RFArithmetic.right f) u=Store.acc 76116%num x by rewrite (Actual _ _ Lit) Right.
     exact (RFJointRegister.fitted _ _ _ _ V RF).
 - left. left. apply RFJointMultiply.inject. apply (RFJoint.alu _ _ _ _ f x Member Alu Sel Hit Own FU Code).
   + rewrite Src. exact (RFJointRegister.fitted _ _ _ _ Left Fit).
   + have EqA:=RFJointI.alias Snap1. rewrite Eq1 in EqA.
     rewrite R1 R2. change (C.fit (Fuint 64) (Store.acc 74839%num u)=Store.acc 76116%num x).
     by rewrite -EqA (Actual _ _ Lit) Right.
 - left. right. apply (RFPaired.commit RFALUWord.output RFALUWord.tag RFALUWord.operands _ _ _ _ z x Sel Hit Own FU Code).
   have AL:=Logic.eq_trans (f_equal (fun id=>Store.acc id u) Src) Left.
   have AR:=Logic.eq_trans (Actual _ _ Lit) (Logic.eq_sym Right).
   exact (conj AL AR).
 - right. left. apply (RFPaired.commit RFShift.output RFShift.tag RFJointShift6.inputs _ _ _ _ z x Sel Hit Own FU Code).
   have Amount:=RFJointLiteral.amount Snap1 ltac:(by rewrite Eq1) ltac:(by rewrite Eq1). rewrite Eq1 in Amount.
   have AL:=Logic.eq_trans (f_equal (fun id=>Store.acc id u) Src) Left.
   have BR:=f_equal (fun id=>low 6 (Store.acc id u)) R1.
   have AR:=Logic.eq_trans BR (Logic.eq_trans Amount (f_equal (low 6) (Logic.eq_sym Right))).
   exact (conj AL AR).
 - right. right. apply (RFCLUI.commit _ _ _ _ x Sel Hit Own FU Code). left.
   exact (conj (Zero Logic.eq_refl) Right).
Qed.
Print Assumptions policy.
End RFJointImmediateOps.
