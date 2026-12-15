From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require ReferenceFrontendIMCSRChoice DecoderMaskDisjoint FrontendIMInstructionDomain ReferenceIMReturnGuardBindings ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection MisaNonCSRReferenceStep MisaReferenceActualChoice ParameterizedRFTransitionCone ActualFlatEdgeView ActualRegisterLane.
Module ReferenceFrontendIMReturnExclusion.









Theorem mask_false word r:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word word ->List.In r NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows ->
 (NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==andB(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r))=false.
Proof.
 move=>[selected[IM Match]]CSR.
 have SelectedMember:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.members selected IM.
 have Member:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_members r CSR.
 have Table:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.disjoint IM.
 have Different:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Table CSR.
 have[W1 _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded selected SelectedMember.
 have[W2 _]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.padded r Member.
 case Compare:(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.literal32 r==andB(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r));last reflexivity.
 move/eqP:Compare=>Other.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 selected)(NutProof.ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.mask32 r)(size_low _ _)W1 W2.
 rewrite Match -Other in Cross. by rewrite Cross eqxx in Different.
Qed.
Section Actual.
Context {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states).
Lemma decoded_csr_false r:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->List.In r NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows ->
 Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id r)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=>IM CSR.
 have Member:=proj1(List.Forall_forall _ _)NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_members r CSR.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_identities CSR.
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
 rewrite MaskValue(mask_false _ r IM CSR)Identity in Compare. exact Compare.
Qed.
Theorem no_returns:
 NutProof.FrontendIMInstructionDomain.FrontendIMInstructionDomain.im_word(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 20870%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\is_zero(Store.acc 21070%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>IM Valid.
 have Decoded:=ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view IM Valid.
 have Ret0:=decoded_csr_false NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_20870 Decoded ltac:(cbn[NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows List.In];tauto).
 have Ret1:=decoded_csr_false NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_21070 Decoded ltac:(cbn[NutProof.ReferenceIMReturnGuardBindings.ReferenceIMReturnGuardBindings.csr_rows List.In];tauto).
 cbn[NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id]in Ret0,Ret1. rewrite Ret0 Ret1. split;reflexivity.
Qed.
End Actual.
End ReferenceFrontendIMReturnExclusion.
Print Assumptions ReferenceFrontendIMReturnExclusion.no_returns.
