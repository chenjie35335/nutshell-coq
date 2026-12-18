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
From NutFixed Require Import RFPortJointDivide RFPortJointExtra RFPortJointMixed RFPortJointDynamic
 RFPortJointRouted RFPortJointMultiply RFPortLink.
Module RFJointCore.
Import RFWriteback RFLaneEvent RFCommit RFCapture.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env S.table S.base TE.vtyp regs dictionary R.eval_module lanes RFArithmetic.families.
Section DivideProof.
Import RFJointDivide.
Theorem divide_verified : RFJointDynamic.realizes accepts E.rules.
Proof.
 move=> PriorRule Valid choices init start xs final u w past Init Log Earlier e
  [k d stalls older n Sel Hit Hist Own FU Code Schedule].
 have Inputs:=RFJointMixed.launch _ Valid choices init start xs final u w past (tag k) Init Log Earlier (tags k).
 have [p [st Tail]]:=RFProduct.suffix _ _ _ _ _ Log (u::w::stalls) (d::older) ltac:(by rewrite Hist).
 destruct k as [| |k|k|k].
 - do 3 left. right.
   apply (RFMDU.commit SD.output SD.tag SD.conditions _ _ _ _ tt d stalls older Sel Hit Hist Own FU Code).
   exists n. exact (RE.schedule_D 4 u w past Inputs n (or_introl Logic.eq_refl) _ _ _ Schedule).
 - do 2 left. right.
   apply (RFMDU.commit SR.output SR.tag SR.conditions _ _ _ _ tt d stalls older Sel Hit Hist Own FU Code).
   exists n. exact (RE.schedule_D 6 u w past Inputs n (or_intror (or_introl Logic.eq_refl)) _ _ _ Schedule).
 - left. right.
   apply (RFMDU.commit SW.output SW.tag SW.conditions _ _ _ _ k d stalls older Sel Hit Hist Own FU Code).
   exists n. destruct k.
   + exact (RE.schedule_W 12 u w past Inputs n (or_introl Logic.eq_refl) _ _ _ Schedule).
   + exact (RE.schedule_W 14 u w past Inputs n (or_intror (or_introl Logic.eq_refl)) _ _ _ Schedule).
 - do 5 left. right.
   apply (RFMDU.commit U.output U.tag U.conditions _ _ _ _ k d stalls older Sel Hit Hist Own FU Code).
   destruct k.
   + have [Q [R T]]:=form_unsigned 5 u w past Inputs ltac:(by left) _ _ _ _ _ _ n Tail Schedule.
     split;first exact Q. by exists n.
   + have [Q [R T]]:=form_unsigned 7 u w past Inputs ltac:(right;by left) _ _ _ _ _ _ n Tail Schedule.
     split;first exact R. by exists n.
 - do 4 left. right.
   apply (RFMDU.commit UW.output UW.tag UW.conditions _ _ _ _ k d stalls older Sel Hit Hist Own FU Code).
   destruct k.
   + have [Q [R T]]:=form_unsigned 13 u w past Inputs ltac:(do 2 right;by left) _ _ _ _ _ _ n Tail Schedule.
     split;first exact Q. exists n. rewrite -!positive. exact T.
   + have [Q [R T]]:=form_unsigned 15 u w past Inputs ltac:(do 3 right;by left) _ _ _ _ _ _ n Tail Schedule.
     split;first exact R. exists n. rewrite -!positive. exact T.
Qed.
End DivideProof.
Section ExtraProof.
Import RFJointExtra.
Theorem extra_verified : RFJointDynamic.realizes accepts E.rules.
Proof.
 move=> PriorRule Valid choices init start xs final u w past Init Log Earlier e
   [n tag a b x newer older Kind Sel Hit Hist Own FU Code A1 A2].
 subst past.
 have L:Store.acc (B.sink a) u=Store.acc 76117%num x:=
    RFJointMixed.operand _ Valid _ _ _ _ _ _ _ _ _ _ _ _ Init Log Earlier A1.
 have R:Store.acc (B.sink b) u=Store.acc 76116%num x:=
    RFJointMixed.operand _ Valid _ _ _ _ _ _ _ _ _ _ _ _ Init Log Earlier A2.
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
End ExtraProof.

Lemma all:RFJointDynamic.realizes RFJointExtra.combined RFIntegerEffects.rules.
Proof.
 exact (RFJointDynamic.combine _ _ _
   (RFJointDynamic.combine _ _ _ RFJointMixed.base divide_verified) extra_verified).
Qed.
Print Assumptions all.
End RFJointCore.
