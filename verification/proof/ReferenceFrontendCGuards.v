From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceCSequentialSetPC RVCFamilyGuards RVCInstructionPatterns ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceFrontendCGuards.
Definition families:=[::RVCFamilyGuards.RVCFamilyGuards.C_XOR;RVCFamilyGuards.RVCFamilyGuards.C_OR;RVCFamilyGuards.RVCFamilyGuards.C_AND;RVCFamilyGuards.RVCFamilyGuards.C_SUBW;RVCFamilyGuards.RVCFamilyGuards.C_ADDW;RVCFamilyGuards.RVCFamilyGuards.C_SD;RVCFamilyGuards.RVCFamilyGuards.C_LD;RVCFamilyGuards.RVCFamilyGuards.C_SDSP;RVCFamilyGuards.RVCFamilyGuards.C_NOP;RVCFamilyGuards.RVCFamilyGuards.C_SUB;RVCFamilyGuards.RVCFamilyGuards.C_ANDI;RVCFamilyGuards.RVCFamilyGuards.C_SW;RVCFamilyGuards.RVCFamilyGuards.C_LW;RVCFamilyGuards.RVCFamilyGuards.C_SWSP].
Definition reference_row f:=match f with
|RVCFamilyGuards.RVCFamilyGuards.C_XOR=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25246|RVCFamilyGuards.RVCFamilyGuards.C_OR=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25391|RVCFamilyGuards.RVCFamilyGuards.C_AND=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25536
|RVCFamilyGuards.RVCFamilyGuards.C_SUBW=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23511|RVCFamilyGuards.RVCFamilyGuards.C_ADDW=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23665|RVCFamilyGuards.RVCFamilyGuards.C_SD=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905
|RVCFamilyGuards.RVCFamilyGuards.C_LD=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204|RVCFamilyGuards.RVCFamilyGuards.C_SDSP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549|RVCFamilyGuards.RVCFamilyGuards.C_NOP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087
|RVCFamilyGuards.RVCFamilyGuards.C_SUB=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25100|RVCFamilyGuards.RVCFamilyGuards.C_ANDI=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25830|RVCFamilyGuards.RVCFamilyGuards.C_SW=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844
|RVCFamilyGuards.RVCFamilyGuards.C_LW=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167|RVCFamilyGuards.RVCFamilyGuards.C_SWSP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562|_=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_25087 end.
Lemma rows:map reference_row families=ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.sequential_rows.
Proof. reflexivity. Qed.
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
Theorem decoded_family_selected f:
 List.In f families ->RVCFamilyGuards.RVCFamilyGuards.guard f(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(reference_row f))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Family Guard.
 have IM:List.In(reference_row f)ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.sequential_rows.
 { rewrite -rows. apply List.in_map. exact Family. }
 have Member:=ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.sequential_members _ IM.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.sequential_identities IM.
 move/eqP:Identity=>Identity.
 have Match:=family_pattern f _ Family Guard.
 rewrite(low_low _ (leqnn 32))in Match.
 pose r:=reference_row f.
 change(andB(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r)in Match.
 change(List.In r ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows)in Member.
 change(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)in Identity.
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
 rewrite MaskValue Match eqxx Identity in Compare.
 rewrite Compare. reflexivity.
Qed.
Theorem decoded_selected:
 (exists f,List.In f families /\ RVCFamilyGuards.RVCFamilyGuards.guard f(low 32(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))) ->
 exists r,List.In r ReferenceCSequentialSetPC.ReferenceCSequentialSetPC.sequential_rows /\ is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>[f[Member Guard]]. exists(reference_row f). split.
 - rewrite -rows. apply List.in_map. exact Member.
 - exact(decoded_family_selected f Member Guard).
Qed.
End Actual.
End ReferenceFrontendCGuards.
