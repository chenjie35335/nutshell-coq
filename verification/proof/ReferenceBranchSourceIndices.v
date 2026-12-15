From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ReferenceAddPathTypeMembers.
From NutProof Require Import ReferenceRFStandardSources.
From NutProof Require ReferenceADDSourceIndices ReferenceBranchInstructionFields ReferenceBranchSelection.
Module ReferenceBranchSourceIndices.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.



Lemma low_bits {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 low 2(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=[::true;true].
Proof.
 move=>Bound Active.
 have Row:=NutProof.ReferenceBranchSelection.ReferenceBranchSelection.member n Bound.
 have [MB[MS[LB LS]]]:=proj1(List.Forall_forall _ _)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.facts(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n)Row.
 have Mask:low 2(zext(32-NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n))(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n)))=ones 2.
 { destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity. }
 have Literal:low 2(zext(32-NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n))(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n)))=[::true;true].
 { destruct n as[|[|[|[|[|[|n]]]]]];try discriminate Bound;reflexivity. }
 have Low:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase[::]_ _ (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_id(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n))(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n))14936%num 32 2(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_width(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n))(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.mask_bits(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n))(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_width(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n))(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.literal_bits(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n))Logic.eq_refl MB MS LB LS
 (ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_type view)
 (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n)_ _ Row(or_introl Logic.eq_refl))
 (NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.node_equation view(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.row n)_ _ Row(or_intror(or_introl Logic.eq_refl)))Active.
 rewrite -DecoderMaskProjection.DecoderMaskProjection.low_andB(DecoderMaskProjection.DecoderMaskProjection.low_mask_ones _ _ _ Mask)Literal in Low. exact Low.
Qed.
Lemma selected_member n right:n<6 ->NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n \in map control(rows right)=true.
Proof. destruct n as[|[|[|[|[|[|n]]]]]];move=>Bound;try discriminate Bound;destruct right;vm_compute;reflexivity. Qed.
Theorem actual_field {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n right:
 n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc(output right)(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract(hi right)(lo right)(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Bound Active. apply(ReferenceADDSourceIndices.ReferenceADDSourceIndices.normal_actual_field view right(low_bits view n Bound Active)(proj1(NutProof.ReferenceBranchInstructionFields.ReferenceBranchInstructionFields.active_instruction view n Bound Active))).
 have M:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (selected_member n right Bound).
 apply List.in_map_iff in M as[r[Same RM]]. exists r. split;first exact RM. by rewrite Same.
Qed.
Theorem actual_indices {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)n:
 n<6 ->is_zero(Store.acc(NutProof.ReferenceBranchSelection.ReferenceBranchSelection.guard n)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 21679%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 19 15(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) /\
 Store.acc 36247%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=extract 24 20(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Bound Active. exact(conj(actual_field view n false Bound Active)(actual_field view n true Bound Active)). Qed.
Print Assumptions actual_indices.
End ReferenceBranchSourceIndices.
