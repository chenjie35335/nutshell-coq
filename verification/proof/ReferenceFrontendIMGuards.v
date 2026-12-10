From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require FrontendIMInstructionDomain ReferenceFrontendIMCSRChoice ReferenceIMCSRGuardExclusion ReferenceMemoryInstructionView ReferenceBitwiseGuardExclusion DecoderMaskSemantics DecoderMaskProjection ActualFlatEdgeView ActualRegisterLane ParameterizedRFTransitionCone.
Module ReferenceFrontendIMGuards.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module G:=ReferenceIMCSRGuardExclusion.ReferenceIMCSRGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module M:=ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Section Actual.
Context {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states).
Lemma decoded_selected:
 D.im_word(Store.acc 14936%num(A.lane_store view)) ->
 exists r,List.In r G.im_rows /\is_zero(Store.acc(B.class_id r)(A.lane_store view))=false.
Proof.
 move=>[r[IM Match]].
 have Member:=proj1(List.Forall_forall _ _)G.members r IM.
 have Identity:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ G.identities IM.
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
 rewrite MaskValue Match eqxx Identity in Compare.
 exists r. split;first exact IM. rewrite Compare. reflexivity.
Qed.
Theorem actual_im_or_idle:
 (is_zero(Store.acc 9772%num(A.lane_store view))=false ->D.im_word(Store.acc 9773%num(A.lane_store view))) ->G.im_or_idle view.
Proof.
 move=>Input. case Valid:(is_zero(Store.acc 9772%num(A.lane_store view)));
 [left;exact Valid|right].
 exact(decoded_selected(ReferenceFrontendIMCSRChoice.ReferenceFrontendIMCSRChoice.decoded_im view(Input Valid)Valid)).
Qed.
End Actual.
Print Assumptions actual_im_or_idle.
End ReferenceFrontendIMGuards.
