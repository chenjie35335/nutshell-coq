From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import LoExpressionFacts.
From NutProof Require ReferenceCControlLegalityNodes ReferenceCSequentialSetPC RVCFamilyGuards RVCInstructionPatterns ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceFrontendCControlGuards.
Definition families:=[::RVCFamilyGuards.RVCFamilyGuards.C_J;RVCFamilyGuards.RVCFamilyGuards.C_BEQZ;RVCFamilyGuards.RVCFamilyGuards.C_BNEZ;RVCFamilyGuards.RVCFamilyGuards.C_JR;RVCFamilyGuards.RVCFamilyGuards.C_JALR].
Definition reference_row f:=match f with
 |RVCFamilyGuards.RVCFamilyGuards.C_J=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832|RVCFamilyGuards.RVCFamilyGuards.C_BEQZ=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26736|RVCFamilyGuards.RVCFamilyGuards.C_BNEZ=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26682
 |RVCFamilyGuards.RVCFamilyGuards.C_JR=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26805|RVCFamilyGuards.RVCFamilyGuards.C_JALR=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26790|_=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26832 end.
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
Lemma compare_selected r:
 List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->
 andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r ->
 Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof. move=>Member Match.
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
 exact Compare.
Qed.
Lemma gated_selected r partner:
 List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows ->ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.and_other r=Some partner ->
 TE.vtyp partner(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 ->
 Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->Store.acc partner(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Member Shape TP Compare Partner.
 have Pending:List.In(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement r)(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements r).
 { unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_statements. rewrite Shape. right;right;left;reflexivity. }
 unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_statement in Pending. rewrite Shape in Pending.
 have Equation:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member Pending.
 have TG:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.actual_type r view(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)Member(or_introl Logic.eq_refl).
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::]_ _ _ _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite TG TP !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Compare Partner in Value.
 change(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true])in Value.
 by rewrite Value.
Qed.
Theorem decoded_family_selected f:
 List.In f families ->RVCFamilyGuards.RVCFamilyGuards.guard f(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(reference_row f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Member Guard.
 have Pattern:=family_pattern f _ Member Guard. rewrite(low_low _ (leqnn 32))in Pattern.
 have Compare:=compare_selected(reference_row f)(members f Member)Pattern.
 destruct f;cbn[families List.In]in Member;try solve[intuition discriminate].
 - by rewrite Compare.
 - by rewrite Compare.
 - by rewrite Compare.
 - apply(gated_selected(reference_row RVCFamilyGuards.RVCFamilyGuards.C_JR)40420%num(members RVCFamilyGuards.RVCFamilyGuards.C_JR Member)(erefl _)(ReferenceCControlLegalityNodes.ReferenceCControlLegalityNodes.type_40420 view)Compare).
   have Value:=ReferenceCControlLegalityNodes.ReferenceCControlLegalityNodes.value_40420 view.
   have /andP[_ Legal]:=Guard.
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero in Legal.
   rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true))in Legal.
   by rewrite Value Legal.
 - apply(gated_selected(reference_row RVCFamilyGuards.RVCFamilyGuards.C_JALR)40424%num(members RVCFamilyGuards.RVCFamilyGuards.C_JALR Member)(erefl _)(ReferenceCControlLegalityNodes.ReferenceCControlLegalityNodes.type_40424 view)Compare).
   have Value:=ReferenceCControlLegalityNodes.ReferenceCControlLegalityNodes.value_40424 view.
   have /andP[_ Legal]:=Guard.
   unfold RVCFamilyGuards.RVCFamilyGuards.legal_fields,RVCFamilyGuards.RVCFamilyGuards.rd_nonzero in Legal.
   rewrite(ReferenceRFStandardSourceLeaves.ReferenceRFStandardSourceLeaves.extract_low 11 7 32 _ (erefl true))in Legal.
   by rewrite Value Legal.
Qed.
End Actual.
End ReferenceFrontendCControlGuards.
