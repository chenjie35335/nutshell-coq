From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers.
From NutProof Require Import ReferenceRFStandardSources.
From NutProof Require ReferenceSRAIWGuardExclusion.
Module ReferenceSRAIWInstructionFields.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Module G:=ReferenceSRAIWGuardExclusion.ReferenceSRAIWGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Lemma low_bits {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 29719%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
Proof.
 move=>Active.
 have [MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)B.facts B.row_29719 G.selected_member.
 have Mask:low 2(zext(32-B.mask_width B.row_29719)(B.mask_bits B.row_29719))=ones 2 by vm_compute.
 have Literal:low 2(zext(32-B.literal_width B.row_29719)(B.literal_bits B.row_29719))=[::true;true] by vm_compute.
 have Low:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase [::] _ _ (B.mask_id B.row_29719)(B.guard_id B.row_29719)14936%num 32 2 (B.mask_width B.row_29719)(B.mask_bits B.row_29719)(B.literal_width B.row_29719)(B.literal_bits B.row_29719)Logic.eq_refl MB MS LB LS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (B.node_equation view B.row_29719 _ _ G.selected_member(or_introl Logic.eq_refl))
 (B.node_equation view B.row_29719 _ _ G.selected_member(or_intror(or_introl Logic.eq_refl)))Active.
 rewrite -DecoderMaskProjection.DecoderMaskProjection.low_andB (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones _ _ _ Mask)Literal in Low. exact Low.
Qed.
Theorem active_instruction {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 29719%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active Accept. have Match:=G.selected_pattern B.row_29719 view G.selected_member Active.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 rewrite Accept in Shape. case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
 - rewrite Shape in Match. vm_compute in Match. discriminate Match.
 - exact(conj Valid Shape).
Qed.
Lemma valid_instruction {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 29719%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=>Active. have Match:=G.selected_pattern B.row_29719 view G.selected_member Active.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite Valid in Shape. rewrite Shape in Match. vm_compute in Match. discriminate Match.
Qed.
End ReferenceSRAIWInstructionFields.
