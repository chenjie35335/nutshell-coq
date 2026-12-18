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
From NutUpdated Require Import RFPortSignedReferenceCore RFPortSignedOwner RFPortSignedRemainderOutput RFPortSignedRemainderSelect RFPortDivUnsignedWord.
Module DUTREMSelectedResult.









Ltac member:=cbn[DUTMULResultBindings.statements List.In];tauto.
Ltac wide:=apply DUTMULResultFacts.type64;cbn[DUTMULResultBindings.targets64 List.In];tauto.
Local Opaque TE.vtyp.
Theorem raw_result {choices phase previous inputs states}(view:ActualFlatEdgeView.edge_view choices phase previous inputs states):
 Store.acc 76033%num(ActualRegisterLane.lane_store view)=from_nat 7 6 ->
 Store.acc 76379%num(ActualRegisterLane.lane_store view)=extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view)).
Proof.
 move=>Function.
 have Div:=DUTDivideControl.control_value view 6 79585%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields List.In];tauto).
 have Rem:=DUTDivideControl.control_value view 6 79639%num true ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.remainder List.In];tauto).
 have Word:=DUTDivideControl.control_value view 6 79630%num false ltac:(cbn[DUTDivideControl.tags List.In];tauto)Function ltac:(cbn[DUTDivideControl.fields DUTDivideControl.word List.In];tauto).
 have EW:=DUTMULResult.mux64 view 79609%num 79630%num 79629%num 79628%num false ltac:(member)ltac:(wide)ltac:(wide)Word.
 have ED:=DUTMULResult.mux64 view 79628%num 79585%num 79636%num 79635%num true ltac:(member)ltac:(wide)ltac:(wide)Div.
 have ER:=DUTMULResult.mux64 view 79636%num 79639%num 79638%num 79637%num true ltac:(member)ltac:(wide)ltac:(wide)Rem.
 have[_ High]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _
 (ActualFlatEdgeView.view_nodes view 79638%num(@Eprim_unop VarOrder.T(Uextr 127 64)(@Eref VarOrder.T 79640%num))ltac:(apply DUTMULResultBindings.pending;member))Logic.eq_refl.
 change(Store.acc 79638%num(ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(extract 127 64(Store.acc 79640%num(ActualRegisterLane.lane_store view))))in High.
 have Typ:=DUTMULResultTypes.field_type view 76379%num(Fuint 64)ltac:(cbn[DUTMULResultTypes.typed_fields List.In];tauto).
 have Out:=ActualRegisterLane.lane_reference_connection view 76379%num 79609%num 64 ltac:(apply DUTMULResultBindings.pending;member)Typ.
 rewrite Out EW ED ER High !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ (size_extract 127 64 _)).
Qed.
Print Assumptions raw_result.
End DUTREMSelectedResult.
Module SignedRemainderMagnitudeAgreement.

Lemma unsigned_remainder left right:
 ReferenceREMUActualArithmetic.calculate left right=uremB(low 64 left)(low 64 right).
Proof.
 unfold ReferenceREMUActualArithmetic.calculate. case Zero:(low 64 right==zeros 64).
 - have Word:low 64 right=zeros 64 by apply/eqP;exact Zero.
   by rewrite Word /uremB udivB0.
 - have Width:size(uremB(low 64 left)(low 64 right))=64 by rewrite size_uremB size_low.
   by rewrite -{1}Width low_size.
Qed.
Theorem magnitude_remainder word left right:
 size word=64 ->
 to_Zpos word=(if Z.eqb(to_Zpos(absB(low 64 right)))0 then to_Zpos(absB(low 64 left))
 else to_Zpos(absB(low 64 left))mod to_Zpos(absB(low 64 right)))%Z ->
 word=uremB(absB(low 64 left))(absB(low 64 right)).
Proof.
 move=>Width Value.
 have LW:size(absB(low 64 left))=64 by rewrite size_absB size_low.
 have RW:size(absB(low 64 right))=64 by rewrite size_absB size_low.
 have LL:low 64(absB(low 64 left))=absB(low 64 left)by rewrite -{1}LW low_size.
 have RL:low 64(absB(low 64 right))=absB(low 64 right)by rewrite -{1}RW low_size.
 have Calculate:=REMU64UnsignedValue.calculate_value(absB(low 64 left))(absB(low 64 right)).
 rewrite unsigned_remainder LL RL in Calculate.
 apply to_Zpos_inj_ss;first by rewrite Width size_uremB LW.
 by rewrite Value Calculate.
Qed.
Theorem signed_remainder word left right:
 size word=64 ->
 to_Zpos word=(if Z.eqb(to_Zpos(absB(low 64 right)))0 then to_Zpos(absB(low 64 left))
 else to_Zpos(absB(low 64 left))mod to_Zpos(absB(low 64 right)))%Z ->
 (if msb(low 64 left)then negB word else word)=sremB(low 64 left)(low 64 right).
Proof.
 move=>Width Value. rewrite(magnitude_remainder word left right Width Value).
 reflexivity.
Qed.
Print Assumptions unsigned_remainder.
Print Assumptions magnitude_remainder.
Print Assumptions signed_remainder.
End SignedRemainderMagnitudeAgreement.

Module RFSignedREM.
Import RFSignedOwner.
Local Opaque lo_module_0_stmts C.reg_ids C.pending C.type_env S.table S.base TE.vtyp regs dictionary.
Definition output (_:unit):=51306%num.
Definition tag (_:unit):=6.
Definition conditions (_:unit) s d past :=
 exists start, schedule (low 64 (Store.acc 30773%num s)) (low 64 (Store.acc 50550%num s)) start 64%Z d past.
Definition accepts:=RFMDU.accepts output tag conditions.
Lemma sign_math word left right :
 size word=64 ->
 to_Zpos word=RFDividerHistory.remainder (a (low 64 left)) (b (low 64 right)) ->
 (if is_zero [::msb (low 64 left)] then word else negB word)=ReferenceREMCoreArithmetic.calculate left right.
Proof.
 move=> Width Raw.
 have Signed:=SignedRemainderMagnitudeAgreement.signed_remainder word left right Width Raw.
 rewrite /ReferenceREMCoreArithmetic.calculate -Signed.
 have WN:size(negB word)=64 by rewrite size_negB Width.
 case Sign:(msb(low 64 left));cbn[is_zero].
 - by rewrite -{1}WN low_size.
 - by rewrite -{1}Width low_size.
Qed.
Theorem checked : RFJoint.proved accepts.
Proof.
 apply (RFMDU.checked output tag conditions).
 move=> choices initial xs states older p0 old0 i0 p1 old1 i1 states1 d r k Log Op [start Steps].
 have [_ [Sign [_ Raw]]]:=RFSignedOwner.result _ _ _ _ _ _ _ _ _ Log Steps.
 unfold output. unfold tag in Op.
 rewrite (FixedREMGuard.actual_value r) (DUTREMSelectedResult.raw_result d Op)
   (DUTDividerRemainderSignRestoration.raw_remainder d) Sign.
 symmetry. apply sign_math; last exact Raw.
 by rewrite (MDUDividerDatapathActual.remainder_slice d) size_extract.
Qed.
Print Assumptions sign_math.
Print Assumptions checked.
End RFSignedREM.
