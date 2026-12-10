From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendIMInstructionDomain ReferenceIMCSRGuardExclusion ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection MisaNonCSRReferenceStep MisaReferenceActualChoice ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceFrontendIMCSRChoice.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module N:=MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma decoded_csr_false r:
 D.im_word(Store.acc 14936%num(A.lane_store view)) ->List.In r G.csr_rows ->
 Store.acc(B.class_id r)(A.lane_store view)=[::false].
Proof.
 move=>IM CSR.
 have Member:=proj1(List.Forall_forall _ _)G.csr_members r CSR.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ G.csr_identities CSR.
 move/eqP:Identity=>Identity.
 have[MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)B.facts r Member.
 have[MT MV]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase[::]_ _ (B.mask_id r)14936%num 32(B.mask_width r)(B.mask_bits r)MB MS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)(B.node_equation view r _ _ Member(or_introl Logic.eq_refl)).
 have Size:size(Store.acc(B.mask_id r)(A.lane_store view))= 32 by rewrite MV P.fit_uint_low size_low.
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase[::]_ _ (B.guard_id r)(B.mask_id r)32(B.literal_width r)(B.literal_bits r)LB LS Size MT(B.node_equation view r _ _ Member(or_intror(or_introl Logic.eq_refl))).
 have[_[_[MaskLow _]]]:=proj1(List.Forall_forall _ _)M.padded r Member.
 change(Store.acc(B.mask_id r)(A.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 32)(andB(Store.acc 14936%num(A.lane_store view))(M.mask32 r)))in MV.
 have MaskValue:Store.acc(B.mask_id r)(A.lane_store view)=andB(low 32(Store.acc 14936%num(A.lane_store view)))(M.mask32 r).
 { by rewrite MV P.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB MaskLow. }
 change(Store.acc(B.guard_id r)(A.lane_store view)=[::M.literal32 r==Store.acc(B.mask_id r)(A.lane_store view)])in Compare.
 rewrite MaskValue(D.software_csr_mask_false _ r IM CSR)Identity in Compare. exact Compare.
Qed.
Lemma decoded_no_csr:
 D.im_word(Store.acc 14936%num(A.lane_store view)) ->N.no_csr_instruction(A.lane_store view).
Proof.
 move=>IM. unfold N.no_csr_instruction.
 have H0:=decoded_csr_false B.row_19917 IM ltac:(cbn[G.csr_rows List.In];tauto).
 have H1:=decoded_csr_false B.row_18992 IM ltac:(cbn[G.csr_rows List.In];tauto).
 have H2:=decoded_csr_false B.row_18066 IM ltac:(cbn[G.csr_rows List.In];tauto).
 have H3:=decoded_csr_false B.row_17133 IM ltac:(cbn[G.csr_rows List.In];tauto).
 have H4:=decoded_csr_false B.row_16207 IM ltac:(cbn[G.csr_rows List.In];tauto).
 have H5:=decoded_csr_false B.row_15276 IM ltac:(cbn[G.csr_rows List.In];tauto).
 cbn[B.class_id]in H0,H1,H2,H3,H4,H5. rewrite H0 H1 H2 H3 H4 H5. repeat split;reflexivity.
Qed.
Lemma decoded_im:
 D.im_word(Store.acc 9773%num(A.lane_store view)) ->is_zero(Store.acc 9772%num(A.lane_store view))=false ->
 D.im_word(Store.acc 14936%num(A.lane_store view)).
Proof.
 move=>IM Valid. rewrite(ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view)Valid.
 case Accept:(is_zero(Store.acc 41233%num(A.lane_store view))).
 - exists B.row_34651. split;[cbn[G.im_rows List.In];tauto|reflexivity].
 - exact(proj2(D.im_word_low32 _)IM).
Qed.
Theorem actual_no_choice:
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->
 S.choice_10205(A.lane_store view)=None.
Proof.
 move=>Input. case Valid:(is_zero(Store.acc 9772%num(A.lane_store view))).
 - by rewrite /S.choice_10205 /S.choice_14580 Valid.
 - exact(N.no_choice _(decoded_no_csr(decoded_im(Input Valid)Valid))).
Qed.
End Actual.
Print Assumptions actual_no_choice.
End ReferenceFrontendIMCSRChoice.
