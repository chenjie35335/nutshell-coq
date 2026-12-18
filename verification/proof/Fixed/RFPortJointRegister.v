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
Module RFJointRegister.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module J:=RFJoint.
Module O:=RFJointOperands.
Module CYC:=RFJointCycle.
Module E:=RFIntegerEffects.
Module A:=RFArithmetic.
Module SH:=RFShift.
Module LT:=RFCompare.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes A.families.
Inductive operation : VarOrder.T -> nat -> Prop :=
 | alu f : List.In f A.families -> RFALU.alu (A.op f) ->
    A.left f=30773%num -> A.right f=50550%num ->
    operation (A.out f) (RFALU.function (A.op f))
 | sh k : SH.left k=30773%num -> SH.right k=50550%num -> operation (SH.output k) (SH.tag k)
 | lt k : List.In k [::LT.SLT;LT.SLTU] -> operation (LT.output k) (LT.tag k).
Inductive accepts e u w past : Prop :=
 | commit n tag x newer older :
   operation n tag -> selected e u=Some n -> wrote (index e) w=true ->
   past=newer++x::older -> owner past=Some x ->
   Store.acc 8279%num w=from_nat 3 0 ->
   Store.acc 76115%num x=from_nat 7 tag ->
   (forall r,O.issued r u w newer x older) -> accepts e u w past.
Lemma fitted a b u y :
 Store.acc b u=y -> C.fit (Fuint 64) y=y -> A.operand a b u=y.
Proof. by rewrite /A.operand;move=>-> F;case:(_==_). Qed.
Theorem verified : CYC.interprets accepts.
Proof.
 move=> choices init start xs final u w past Init Log Earlier e
   [n tag x newer older Kind Sel Hit Hist Own FU Code Both].
 subst past.
 have Take r:=O.operand _ E.verified choices init start xs final u w newer x older false r
    Init Log Earlier (Both r).
 have Left:Store.acc 30773%num u=Store.acc 76117%num x:=Take false.
 have Right:Store.acc 50550%num u=Store.acc 76116%num x:=Take true.
 have Fit r:C.fit (Fuint 64) (Store.acc (O.port false r) x)=Store.acc (O.port false r) x.
 { have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
   have [px [sx [ix [v [_ [_ [stx [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
   have H:=O.value Snap false r. cbn zeta in H. rewrite Eq in H.
   by rewrite H O.T.fit_uint_low low_low. }
 destruct Kind as [f Member Op L R|k L R|k Cases].
 - apply RFJointMultiply.inject.
   apply (J.alu _ _ _ _ f x Member Op Sel Hit Own FU Code).
   + rewrite L. exact (fitted _ _ _ _ Left (Fit false)).
   + rewrite R. exact (fitted _ _ _ _ Right (Fit true)).
 - do 9 left. right.
   apply (RFPaired.commit SH.output SH.tag SH.operands _ _ _ _ k x Sel Hit Own FU Code).
   rewrite /SH.operands L R. exact (conj Left Right).
 - do 8 left. right.
   apply (RFPaired.commit LT.output LT.tag LT.operands _ _ _ _ k x Sel Hit Own FU Code).
   split.
   + rewrite Left -O.T.fit_uint_low. exact (Fit false).
   + destruct Cases as [<-|[<-|[]]];cbn [LT.right];rewrite Right -O.T.fit_uint_low;exact (Fit true).
Qed.
Definition combined:=J.union accepts RFJointMultiply.accepts.
Lemma union_verified : CYC.interprets combined.
Proof.
 move=> choices init start xs final u w past Init Log Earlier e [ALU|MUL].
 - exact (verified _ _ _ _ _ _ _ _ Init Log Earlier e ALU).
 - exact (RFJointMultiply.verified _ _ _ _ _ _ _ _ Init Log Earlier e MUL).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 CYC.supported combined choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (CYC.generated combined union_verified choices inputs result). Qed.
Print Assumptions verified.
Print Assumptions generated.
End RFJointRegister.
