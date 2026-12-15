From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceCLegalityNodes ReferenceCSequentialSetPC RVCFamilyGuards RVCInstructionPatterns ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceFrontendCLegalGuards.
Definition families:=[::RVCFamilyGuards.RVCFamilyGuards.C_ADDI4SPN;RVCFamilyGuards.RVCFamilyGuards.C_ADDI;RVCFamilyGuards.RVCFamilyGuards.C_ADDIW;RVCFamilyGuards.RVCFamilyGuards.C_LI;RVCFamilyGuards.RVCFamilyGuards.C_ADDI16SP;RVCFamilyGuards.RVCFamilyGuards.C_LUI;RVCFamilyGuards.RVCFamilyGuards.C_SRLI;RVCFamilyGuards.RVCFamilyGuards.C_SRAI;RVCFamilyGuards.RVCFamilyGuards.C_SLLI;RVCFamilyGuards.RVCFamilyGuards.C_LWSP;RVCFamilyGuards.RVCFamilyGuards.C_LDSP;RVCFamilyGuards.RVCFamilyGuards.C_MV;RVCFamilyGuards.RVCFamilyGuards.C_ADD].
Definition reference_row f:=match f with
|RVCFamilyGuards.RVCFamilyGuards.C_ADDI4SPN=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26257
|RVCFamilyGuards.RVCFamilyGuards.C_ADDI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26383
|RVCFamilyGuards.RVCFamilyGuards.C_ADDIW=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23817
|RVCFamilyGuards.RVCFamilyGuards.C_LI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26604
|RVCFamilyGuards.RVCFamilyGuards.C_ADDI16SP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26351
|RVCFamilyGuards.RVCFamilyGuards.C_LUI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26510
|RVCFamilyGuards.RVCFamilyGuards.C_SRLI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26061
|RVCFamilyGuards.RVCFamilyGuards.C_SRAI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25944
|RVCFamilyGuards.RVCFamilyGuards.C_SLLI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26176
|RVCFamilyGuards.RVCFamilyGuards.C_LWSP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790
|RVCFamilyGuards.RVCFamilyGuards.C_LDSP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778
|RVCFamilyGuards.RVCFamilyGuards.C_MV=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25755
|RVCFamilyGuards.RVCFamilyGuards.C_ADD=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25679|_=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26383 end.
Definition partner f:VarOrder.T:=match f with
|RVCFamilyGuards.RVCFamilyGuards.C_ADDI4SPN=>36063%num
|RVCFamilyGuards.RVCFamilyGuards.C_ADDI=>40444%num
|RVCFamilyGuards.RVCFamilyGuards.C_ADDIW=>40484%num
|RVCFamilyGuards.RVCFamilyGuards.C_LI=>40428%num
|RVCFamilyGuards.RVCFamilyGuards.C_ADDI16SP=>40453%num
|RVCFamilyGuards.RVCFamilyGuards.C_LUI=>40432%num
|RVCFamilyGuards.RVCFamilyGuards.C_SRLI=>39941%num
|RVCFamilyGuards.RVCFamilyGuards.C_SRAI=>39958%num
|RVCFamilyGuards.RVCFamilyGuards.C_SLLI=>40459%num
|RVCFamilyGuards.RVCFamilyGuards.C_LWSP=>40690%num
|RVCFamilyGuards.RVCFamilyGuards.C_LDSP=>41049%num
|RVCFamilyGuards.RVCFamilyGuards.C_MV=>40469%num
|RVCFamilyGuards.RVCFamilyGuards.C_ADD=>40476%num|_=>40444%num end.
Lemma members f:List.In f families ->List.In(reference_row f)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct f;cbn[families List.In];intro Member;try solve[intuition discriminate];unfold reference_row;cbn[ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows List.In];tauto. Qed.
Lemma masks f:List.In f families ->
 low 32(RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row f)))=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32(reference_row f) /\
 low 32(RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(RVCFamilyGuards.RVCFamilyGuards.row f)))=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32(reference_row f).
Proof. destruct f;cbn[families List.In];intro Member;try solve[intuition discriminate];split;reflexivity. Qed.
Lemma family_pattern f word:List.In f families ->RVCFamilyGuards.RVCFamilyGuards.guard f word ->
 andB(low 32 word)(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32(reference_row f))=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32(reference_row f).
Proof.
 move=>Member /andP[/eqP Match _].
 have[Mask Literal]:=masks f Member.
 have Low:=f_equal (low 32) Match.
 rewrite(low_low _ (erefl true:32<=64)) DecoderMaskProjection.DecoderMaskProjection.low_andB Mask Literal in Low.
 exact(esym Low).
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma partner_type f:List.In f families ->TE.vtyp(partner f)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1.
Proof.
 destruct f;cbn[families List.In];intro Member;try solve[intuition discriminate].
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_36063 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40444 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40484 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40428 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40453 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40432 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_39941 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_39958 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40459 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40690 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_41049 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40469 view).
 - exact(ReferenceCLegalityNodes.ReferenceCLegalityNodes.type_40476 view).
Qed.
Lemma partner_value f:List.In f families ->
 Store.acc(partner f)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::RVCFamilyGuards.RVCFamilyGuards.legal_fields f(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))].
Proof.
 destruct f;cbn[families List.In];intro Member;try solve[intuition discriminate].
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_36063 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40444 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40484 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40428 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40453 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40432 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_39941 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_39958 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40459 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40690 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_41049 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40469 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
 - rewrite (ReferenceCLegalityNodes.ReferenceCLegalityNodes.value_40476 view).
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero,RVCFamilyGuards.RVCFamilyGuards.rs2_nonzero,RVCFamilyGuards.RVCFamilyGuards.nzimm.
   rewrite ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 6 2 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 12 32 _ (erefl true)) ?(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 12 5 32 _ (erefl true)).
   reflexivity.
Qed.
Theorem decoded_family_selected f:
 List.In f families ->RVCFamilyGuards.RVCFamilyGuards.guard f(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(reference_row f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Family Guard.
 have Member:=members f Family.
 have Match:=family_pattern f _ Family Guard.
 rewrite(low_low _ (leqnn 32))in Match.
 pose r:=reference_row f.
 change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)in Match.
 change(List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)in Member.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::]_ _ (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)14936%num 32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))= 32 by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::]_ _ (ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)32(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)LB LS Size MT(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 have[_[_[MaskLow _]]]:=proj1(List.Forall_forall _ _)ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Member.
 change(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(andB(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)))in MV.
 have MaskValue:Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r).
 { by rewrite MV ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB MaskLow. }
 change(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)])in Compare.
 rewrite MaskValue Match eqxx in Compare.
 have Partner:=partner_value f Family.
 have /andP[_ Legal]:=Guard. rewrite Legal in Partner.
 have Shape:ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.and_other r=Some(partner f).
 { destruct f;cbn[families List.In]in Family;try solve[intuition discriminate];reflexivity. }
 have Pending:List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements r).
 { unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements. rewrite Shape. right;right;left;reflexivity. }
 unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement in Pending. rewrite Shape in Pending.
 have Equation:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member Pending.
 have TG:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.actual_type r view(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)Member(or_introl Logic.eq_refl).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TG (partner_type f Family) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Compare Partner in Value.
 change(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Value.
 by rewrite Value.
Qed.
End Actual.
End ReferenceFrontendCLegalGuards.
