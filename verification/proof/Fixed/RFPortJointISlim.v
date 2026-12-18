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
From NutFixed Require Import RFPortJointImmRoutes RFPortJointImmWidths RFPortJointImmValue.
Module RFJointISlim.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes RFArithmetic.families.
Lemma alias {choices phase states state te} (snap:S.snapshot choices phase states state te) :
 Store.acc 52564%num (C.current_values state)=C.fit (Fuint 64) (Store.acc 74839%num (C.current_values state)).
Proof.
 have [_ [_ [A1 _]]]:=RFJointImmValue.lens.
 have [L _]:=andP RFJointImmediate.link2.
 have [_ V]:=CSRRead.read snap _ _ L Logic.eq_refl.
 rewrite /CSRRead.ref RFJointOperands.T.value_ref in V.
 cbn [LoFirrtl.type_of_fexpr] in V. by rewrite (RFImmediateWidths.widths snap _ _ A1) in V.
Qed.
Inductive accepts e u w past : Prop :=
 | commit f x newer older :
   List.In f RFArithmetic.families -> RFALU.alu (RFArithmetic.op f) ->
   RFArithmetic.left f=30773%num -> RFArithmetic.right f=74839%num -> RFArithmetic.right_alias f=52564%num ->
   selected e u=Some (RFArithmetic.out f) -> wrote (index e) w=true ->
   past=newer++x::older -> owner past=Some x ->
   Store.acc 8279%num w=from_nat 3 0 ->
   Store.acc 76115%num x=from_nat 7 (RFALU.function (RFArithmetic.op f)) ->
   RFJointOperands.issued false u w newer x older -> RFJointImmOwner.source u older -> accepts e u w past.
Theorem verified:RFJointDynamic.realizes accepts RFIntegerEffects.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e
   [f x newer older Member Alu L R Alias Sel Hit Hist Own FU Code A1 A2].
 subst past.
 have Left:Store.acc 30773%num u=Store.acc 76117%num x:=
   RFJointOperands.operand _ Valid _ _ _ _ _ _ _ _ _ _ false false Init Log Earlier A1.
 have Right:=RFJointImmOwner.actual _ _ _ _ _ _ _ _ _ _ Init Log A2.
 have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
 have [px [sx [ix [v [_ [_ [stx [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have [pp [sp [ip [u1 [_ [_ [stp [te1 [Snap1 Eq1]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 have Fit:C.fit (Fuint 64) (Store.acc 76117%num x)=Store.acc 76117%num x.
 { have H:=RFJointOperands.value Snap false false. cbn zeta in H. rewrite Eq in H.
   change (Store.acc 76117%num x=low 64 (Store.acc 8356%num x)) in H.
   by rewrite H RFJointOperands.T.fit_uint_low low_low. }
 have EqA:=alias Snap1. rewrite Eq1 in EqA.
 apply RFJointMultiply.inject. apply (RFJoint.alu _ _ _ _ f x Member Alu Sel Hit Own FU Code).
 - rewrite L. exact (RFJointRegister.fitted _ _ _ _ Left Fit).
 - rewrite R Alias. change (C.fit (Fuint 64) (Store.acc 74839%num u)=Store.acc 76116%num x).
   by rewrite -EqA.
Qed.
Print Assumptions verified.
End RFJointISlim.
