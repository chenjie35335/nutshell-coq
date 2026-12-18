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
From NutFixed Require Import RFPortJointRouted RFPortJointRegister RFPortJointDivide RFPortLink.
Module RFJointExtra.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Module J:=RFJoint.
Module O:=RFJointOperands.
Module CYC:=RFJointCycle.
Module E:=RFIntegerEffects.
Module A:=RFArithmetic.
Module B:=RFJointRouted.
Module U:=RFUpper.
Inductive operation : VarOrder.T -> nat -> B.origin -> B.origin -> Prop :=
 | binary f a b : List.In f A.families -> RFALU.alu (A.op f) ->
     A.left f=B.sink a -> A.right f=B.sink b ->
     operation (A.out f) (RFALU.function (A.op f)) a b
 | move : operation (U.output U.CMV) 64 B.Zero (B.Direct true)
 | swap : operation (U.output U.CMV) 64 (B.Direct true) B.Zero.
Inductive accepts e u w past : Prop :=
 | commit n tag a b x newer older :
   operation n tag a b -> selected e u=Some n -> wrote (index e) w=true ->
   past=newer++x::older -> owner past=Some x ->
   Store.acc 8279%num w=from_nat 3 0 -> Store.acc 76115%num x=from_nat 7 tag ->
   B.issued a false u w newer x older -> B.issued b true u w newer x older ->
   accepts e u w past.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes A.families.
Theorem verified : CYC.interprets accepts.
Proof.
 move=> choices init start xs final u w past Init Log Earlier e
   [n tag a b x newer older Kind Sel Hit Hist Own FU Code A1 A2].
 subst past.
 have L:Store.acc (B.sink a) u=Store.acc 76117%num x:=
    B.operand _ _ _ _ _ _ _ _ _ _ _ _ Init Log Earlier A1.
 have R:Store.acc (B.sink b) u=Store.acc 76116%num x:=
    B.operand _ _ _ _ _ _ _ _ _ _ _ _ Init Log Earlier A2.
 have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::newer) (x::older) Logic.eq_refl.
 have [px [sx [ix [v [_ [_ [stx [te [Snap Eq]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Tail.
 have Fit r:C.fit (Fuint 64) (Store.acc (O.port false r) x)=Store.acc (O.port false r) x.
 { have H:=O.value Snap false r. cbn zeta in H. rewrite Eq in H.
   by rewrite H O.T.fit_uint_low low_low. }
 have Exec:=O.execution _ _ _ _ _ Log.
 have [old [Root [_ Trace]]]:=RFTrace.replay _ _ _ _ _ Init Exec.
 have [q [s [i [view [_ [_ [r [env [Actual V]]]]]]]]]:=RFProduct.peel _ _ _ _ _ _ Log.
 rewrite (S.root Actual) in Root. have Same:=Some_inj Root. subst old.
 have Zero:=proj2 (RFJointReads.zero _ _ _ _ _ _ Init Trace) (O.samples _ _ _ _ _ _ Log). rewrite V in Zero.
 destruct Kind as [f a b Member Alu X Y| |].
 - apply RFJointMultiply.inject. apply (J.alu _ _ _ _ f x Member Alu Sel Hit Own FU Code).
   + rewrite X. exact (RFJointRegister.fitted _ _ _ _ L (Fit false)).
   + rewrite Y. exact (RFJointRegister.fitted _ _ _ _ R (Fit true)).
 - do 6 left. right. apply (U.commit _ _ _ _ U.CMV x Sel Hit Own FU Code). left.
   split;[rewrite -L;exact Zero|exact (Logic.eq_sym R)].
 - do 6 left. right. apply (U.commit _ _ _ _ U.CMV x Sel Hit Own FU Code). right.
   split;[rewrite -R;exact Zero|exact (Logic.eq_sym L)].
Qed.
Definition combined:=J.union RFJointDivide.combined accepts.
Lemma union_verified : CYC.interprets combined.
Proof.
 move=> choices init start xs final u w past Init Log Earlier e [Reg|Extra].
 - exact (RFJointDivide.union_verified _ _ _ _ _ _ _ _ Init Log Earlier e Reg).
 - exact (verified _ _ _ _ _ _ _ _ Init Log Earlier e Extra).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 CYC.supported combined choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (CYC.generated combined union_verified choices inputs result). Qed.
Print Assumptions generated.
End RFJointExtra.
