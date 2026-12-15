From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers.
From NutProof Require Import ReferenceRFStandardSources.
From NutProof Require ReferenceLUIGuardExclusion.
Module ReferenceAUIPCInstructionFields.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.


Lemma selected_member:List.In NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911 NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 106 right;left;reflexivity. Qed.
Lemma low_bits {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 33911%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
Proof.
 move=>Active.
 have [MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911 selected_member.
 have Mask:low 2(zext(32-NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911))=ones 2 by vm_compute.
 have Literal:low 2(zext(32-NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911))=[::true;true] by vm_compute.
 have Low:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase [::] _ _ (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911)14936%num 32 2 (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911)(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911)Logic.eq_refl MB MS LB LS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911 _ _ selected_member(or_introl Logic.eq_refl))
 (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911 _ _ selected_member(or_intror(or_introl Logic.eq_refl)))Active.
 rewrite -DecoderMaskProjection.DecoderMaskProjection.low_andB (DecoderMaskProjection.DecoderMaskProjection.low_mask_ones _ _ _ Mask)Literal in Low. exact Low.
Qed.
Theorem active_instruction {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 33911%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\
 Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=low 32(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have Match:=NutProof.ReferenceLUIGuardExclusion.ReferenceLUIGuardExclusion.selected_pattern NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_33911 view selected_member Active.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
 - rewrite Shape in Match. vm_compute in Match. discriminate Match.
 - case Original:(is_zero(Store.acc 41233%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Shape.
   + rewrite Shape in Match. vm_compute in Match. discriminate Match.
   + exact(conj Valid(conj Original Shape)).
Qed.
Lemma valid_instruction {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 33911%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. move=>Active;exact(proj1(active_instruction view Active)). Qed.
End ReferenceAUIPCInstructionFields.
