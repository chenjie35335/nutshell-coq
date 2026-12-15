From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendIMCLegalInstructionDomain ReferenceIMCSRGuardExclusion ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection MisaNonCSRReferenceStep MisaReferenceActualChoice ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceFrontendIMCLegalCSRChoice.
Section Actual.
Context {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma decoded_csr_false r:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->List.In r ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows ->
 Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>IM CSR.
 have Member:=proj1(List.Forall_forall _ _)ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_members r CSR.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_identities CSR.
 move/eqP:Identity=>Identity.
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
 rewrite MaskValue(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.software_csr_mask_false _ r IM CSR)Identity in Compare. exact Compare.
Qed.
Lemma decoded_no_csr:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.no_csr_instruction(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>IM. unfold MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.no_csr_instruction.
 have H0:=decoded_csr_false ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917 IM ltac:(cbn[ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H1:=decoded_csr_false ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992 IM ltac:(cbn[ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H2:=decoded_csr_false ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066 IM ltac:(cbn[ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H3:=decoded_csr_false ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133 IM ltac:(cbn[ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H4:=decoded_csr_false ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207 IM ltac:(cbn[ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H5:=decoded_csr_false ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276 IM ltac:(cbn[ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 cbn[ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id]in H0,H1,H2,H3,H4,H5. rewrite H0 H1 H2 H3 H4 H5. repeat split;reflexivity.
Qed.
Lemma decoded_imc:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>IM Valid. rewrite(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)Valid.
 case Accept:(is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - left. exists ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651. split;[cbn[ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows List.In];tauto|reflexivity].
 - exact(proj2(FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word_low32 _)IM).
Qed.
Theorem actual_no_choice:
 (is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(ActualRegisterLane.ActualRegisterLane.lane_store view)=None.
Proof.
 move=>Input. case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite /MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205 /MisaReferenceActualChoice.MisaReferenceActualChoice.choice_14580 Valid.
 - exact(MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.no_choice _(decoded_no_csr(decoded_imc(Input Valid)Valid))).
Qed.
End Actual.

End ReferenceFrontendIMCLegalCSRChoice.
