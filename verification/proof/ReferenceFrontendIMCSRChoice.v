From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendIMInstructionDomain ReferenceIMCSRGuardExclusion ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection MisaNonCSRReferenceStep MisaReferenceActualChoice ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceFrontendIMCSRChoice.









Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma decoded_csr_false r:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->List.In r NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows ->
 Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>IM CSR.
 have Member:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_members r CSR.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_identities CSR.
 move/eqP:Identity=>Identity.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::]_ _ (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)14936%num 32(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))= 32 by rewrite MV NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::]_ _ (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)32(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width r)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits r)LB LS Size MT(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 have[_[_[MaskLow _]]]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Member.
 change(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(andB(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)))in MV.
 have MaskValue:Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=andB(low 32(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r).
 { by rewrite MV NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB MaskLow. }
 change(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)])in Compare.
 rewrite MaskValue(NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.software_csr_mask_false _ r IM CSR)Identity in Compare. exact Compare.
Qed.
Lemma decoded_no_csr:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->NutProof.MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.no_csr_instruction(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>IM. unfold NutProof.MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.no_csr_instruction.
 have H0:=decoded_csr_false NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_19917 IM ltac:(cbn[NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H1:=decoded_csr_false NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18992 IM ltac:(cbn[NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H2:=decoded_csr_false NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_18066 IM ltac:(cbn[NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H3:=decoded_csr_false NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_17133 IM ltac:(cbn[NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H4:=decoded_csr_false NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_16207 IM ltac:(cbn[NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 have H5:=decoded_csr_false NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_15276 IM ltac:(cbn[NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.csr_rows List.In];tauto).
 cbn[NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id]in H0,H1,H2,H3,H4,H5. rewrite H0 H1 H2 H3 H4 H5. repeat split;reflexivity.
Qed.
Lemma decoded_im:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>IM Valid. rewrite(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)Valid.
 case Accept:(is_zero(Store.acc 41233%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - exists NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_34651. split;[cbn[NutProof.ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.im_rows List.In];tauto|reflexivity].
 - exact(proj2(NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word_low32 _)IM).
Qed.
Theorem actual_no_choice:
 (is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))) ->
 NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=None.
Proof.
 move=>Input. case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - by rewrite /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_10205 /NutProof.MisaReferenceActualChoice.MisaReferenceActualChoice.choice_14580 Valid.
 - exact(NutProof.MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.no_choice _(decoded_no_csr(decoded_im(Input Valid)Valid))).
Qed.
End Actual.
Print Assumptions actual_no_choice.
End ReferenceFrontendIMCSRChoice.
