From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require Import UpdatedNutCoreModel ParameterizedRFTransitionCone
 IndexedRegisterFrames LoRFRegisterFacts TLBRegisterProjection X0ConnectionEquations.
From NutUpdated Require Import UpdatedStatic.
From NutProof Require Import LoRunPrefixSamples RFReadComparison.
From NutUpdated Require Import TLBExecution RFPortCertificates RFPortRegister RFPortTransition ResetExecution.
From NutProof Require Import ReferenceRFEffectSemantics.
From NutUpdated Require Import CheckerRows CheckerWiring CheckerRoutes RFPortRun.
Import CheckerRows.CheckerRows ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
From NutProof Require Import TypeFlowCertificates.
From NutUpdated Require Import RFPortReference.
Import ReferenceLayout.
From NutProof Require LoExpressionFacts.
From NutUpdated Require Import RFPortTypes RFPortEffect RFPortObservation RFPortAssertions.
Import ReferenceTypes RFEffect RFObservation RFAssertions.
From NutUpdated Require Import RFPortArithmetic RFPortLocalStep RFPortWriteback RFPortCapture RFPortCommit RFPortALU RFPortProduct.
Import ActualFlatEdgeView ActualRegisterLane RFLocalStep.
From NutProof Require Import ValueFlowCertificates ValueFlowTypedTargets SignedShift64Facts LoExpressionFacts.
From NutUpdated Require Import RFPortStorage RFPortIMC RFPortBitwise DUTAdd64Cone RFPortMul.
From NutUpdated Require Import RFPortMulPipeline RFPortJoint RFPortPaired RFPortLink.
From NutProof Require MDUDividerBitvectorIteration MDUDividerPackedInvariantMath MDUDividerZeroPackedMath MDUDividerShiftMath.
From NutUpdated Require Import RFPortShiftRef RFPortDivider RFPortDivUnsigned. From NutProof Require Import MUL64Arithmetic Word32SignExtensionFacts.
From NutUpdated Require Import RFPortDivUnsignedWord RFPortSignedLaunch RFPortSignedOwner
 RFPortSignedWordOwner RFPortSignedReferenceSelect RFPortSignedOutput RFPortSignedDIV
 RFPortSignedReferenceCore RFPortSignedRemainderOutput RFPortSignedREM RFPortSignedWordReference.
From NutProof Require SignedWordQuotientAgreement.
Module DUTSignedWordControl.

Section Actual.
Context {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states).
Theorem selected_word tag:
 List.In tag[::12;14] ->
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 tag ->
 Store.acc 76379%num(ActualRegisterLane.lane_store view)=
 Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(Store.acc 79628%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Member Function. apply MDUWordResult.selected_word.
 destruct Member as [E|[E|E]]; [subst tag|subst tag|contradiction];
 [exact (DUTDivideControl.control_value view 12 79630%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto) Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.word List.In];tauto))|exact (DUTDivideControl.control_value view 14 79630%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto) Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.word List.In];tauto))].
Qed.
End Actual.
End DUTSignedWordControl.
Module DUTSignedWordSelectedResult.

Ltac member:=cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem unword_remainder {choices phase previous inputs states}
 (view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 14 ->
 Store.acc 79628%num(ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Div:=DUTDivideControl.control_value view 14 79585%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields List.In];tauto).
 have Rem:=DUTDivideControl.control_value view 14 79639%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.remainder List.In];tauto).
 have ED:=DUTMULResult.mux64 view 79628%num 79585%num 79636%num 79635%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.mux64 view 79636%num 79639%num 79638%num 79637%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79638%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 79640%num))ltac:(apply DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 79638%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view))))in High.
 rewrite ED ER High !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
End DUTSignedWordSelectedResult.

Module RFSignedWord.
Import RFSignedOwner RFSignedWordOwner.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Inductive kind:=DIVW|REMW.
Definition output k:=match k with DIVW=>50926%num|REMW=>50666%num end.
Definition tag k:=match k with DIVW=>12|REMW=>14 end.
Definition conditions (_:kind) s d past :=
 exists start, RFSignedWordOwner.schedule (W.calculate (Store.acc 30773%num s)) (W.calculate (Store.acc 50550%num s)) start 64%Z d past.
Definition accepts:=RFMDU.accepts output tag conditions.
Lemma quotient word left right : size word=64 ->
 to_Zpos word=RFDividerHistory.quotient (a (W.calculate left)) (b (W.calculate right)) ->
 W.calculate (if is_zero [::negative (W.calculate left) (W.calculate right)] then word else negB word)=
 SignedWordQuotientAgreement.SignedWordQuotientAgreement.calculate left right.
Proof.
 move=> Width Raw.
 have Eq:=RFSignedDIV.sign_math word (W.calculate left) (W.calculate right) Width.
 rewrite !W.low64 in Eq. rewrite (Eq Raw).
 exact (SignedWordQuotientAgreement.SignedWordQuotientAgreement.actual_word_quotient left right).
Qed.
Lemma remainder word left right : size word=64 ->
 to_Zpos word=RFDividerHistory.remainder (a (W.calculate left)) (b (W.calculate right)) ->
 W.calculate (if is_zero [::msb (W.calculate left)] then word else negB word)=
 W.calculate (ReferenceREMWCoreArithmetic.calculate left right).
Proof.
 move=> Width Raw.
 have Eq:=SignedRemainderMagnitudeAgreement.signed_remainder word (W.calculate left) (W.calculate right) Width.
 rewrite !W.low64 in Eq.
 rewrite -SignedWordRemainderAgreement.actual_word_remainder -(Eq Raw).
 by case: (msb (W.calculate left)).
Qed.
Theorem checked:RFJoint.proved accepts.
Proof.
 apply (RFMDU.checked output tag conditions).
 move=> choices initial xs states older p0 old0 i0 p1 old1 i1 states1 d r k Log Op [start Steps].
 have [Q [R [Div Rem]]]:=RFSignedWordOwner.result _ _ _ _ _ _ _ _ _ Log Steps.
 destruct k;cbn [output tag] in Op |- *.
 - rewrite (ReferenceDIVWActualGuard.actual_value r)
     (DUTSignedWordControl.selected_word d 12 ltac:(by left) Op)
     (DUTDivideZeroResult.unword_quotient d 12 ltac:(do 2 right;by left) Op)
     (DUTDividerQuotientSignRestoration.raw_quotient d) Q.
   symmetry. exact (quotient _ _ _ (MDUDividerPackedObservation.low_width d) Div).
 - rewrite (ReferenceREMWOverflowGuard.actual_value r)
     (DUTSignedWordControl.selected_word d 14 ltac:(right;by left) Op)
     (DUTSignedWordSelectedResult.unword_remainder d Op)
     (DUTDividerRemainderSignRestoration.raw_remainder d) R.
   symmetry. apply remainder;last exact Rem.
   by rewrite (MDUDividerDatapathActual.remainder_slice d) size_extract.
Qed.
Print Assumptions quotient.
Print Assumptions remainder.
Print Assumptions checked.
End RFSignedWord.
