From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceFrontendIMCSRChoice DecoderMaskDisjoint FrontendIMInstructionDomain ReferenceIMReturnGuardBindings ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection MisaNonCSRReferenceStep MisaReferenceActualChoice ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceFrontendIMReturnExclusion.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module G:=ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module N:=MisaNonCSRReferenceStep.MisaNonCSRReferenceStep.
Module S:=MisaReferenceActualChoice.MisaReferenceActualChoice.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Theorem mask_false word r:
 D.im_word word ->List.In r G.csr_rows ->
 (M.literal32 r==andB(low 32 word)(M.mask32 r))=false.
Proof.
 move=>[selected[IM Match]]CSR.
 have SelectedMember:=proj1(List.Forall_forall _ _)G.members selected IM.
 have Member:=proj1(List.Forall_forall _ _)G.csr_members r CSR.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ G.disjoint IM.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table CSR.
 have[W1 _]:=proj1(List.Forall_forall _ _)M.padded selected SelectedMember.
 have[W2 _]:=proj1(List.Forall_forall _ _)M.padded r Member.
 case Compare:(M.literal32 r==andB(low 32 word)(M.mask32 r));last reflexivity.
 move/eqP:Compare=>Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(M.mask32 selected)(M.mask32 r)(size_low _ _)W1 W2.
 rewrite Match -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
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
 rewrite MaskValue(mask_false _ r IM CSR)Identity in Compare. exact Compare.
Qed.
Theorem no_returns:
 D.im_word(Store.acc 9773%num(A.lane_store view)) ->is_zero(Store.acc 9772%num(A.lane_store view))=false ->
 is_zero(Store.acc 20870%num(A.lane_store view))=true /\is_zero(Store.acc 21070%num(A.lane_store view))=true.
Proof.
 move=>IM Valid.
 have Decoded:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view IM Valid.
 have Ret0:=decoded_csr_false B.row_20870 Decoded ltac:(cbn[G.csr_rows List.In];tauto).
 have Ret1:=decoded_csr_false B.row_21070 Decoded ltac:(cbn[G.csr_rows List.In];tauto).
 cbn[B.class_id]in Ret0,Ret1. rewrite Ret0 Ret1. split;reflexivity.
Qed.
End Actual.
End ReferenceFrontendIMReturnExclusion.
Print Assumptions ReferenceFrontendIMReturnExclusion.no_returns.
