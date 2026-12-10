From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require DUTClassMaskConditions DUTBitwiseFunctionSelection DecoderMaskSelectedLow.
Module DUTMemoryFURowSemantics.
Definition mask32 e:=zext(32-DUTClassMaskConditions.DUTClassMaskConditions.mask_width e)(DUTClassMaskConditions.DUTClassMaskConditions.mask_word e).
Definition literal32 e:=zext(32-DUTClassMaskConditions.DUTClassMaskConditions.literal_width e)(DUTClassMaskConditions.DUTClassMaskConditions.literal_word e).
Definition padded_facts e:=DUTClassMaskConditions.DUTClassMaskConditions.mask_width e<=32 /\size(DUTClassMaskConditions.DUTClassMaskConditions.mask_word e)=DUTClassMaskConditions.DUTClassMaskConditions.mask_width e /\
 DUTClassMaskConditions.DUTClassMaskConditions.literal_width e<=32 /\size(DUTClassMaskConditions.DUTClassMaskConditions.literal_word e)=DUTClassMaskConditions.DUTClassMaskConditions.literal_width e /\
 size(mask32 e)=32 /\size(literal32 e)=32 /\
 zext(64-DUTClassMaskConditions.DUTClassMaskConditions.mask_width e)(DUTClassMaskConditions.DUTClassMaskConditions.mask_word e)=zext 32(mask32 e) /\
 zext(64-DUTClassMaskConditions.DUTClassMaskConditions.literal_width e)(DUTClassMaskConditions.DUTClassMaskConditions.literal_word e)=zext 32(literal32 e) /\
 low 32(zext(64-DUTClassMaskConditions.DUTClassMaskConditions.mask_width e)(DUTClassMaskConditions.DUTClassMaskConditions.mask_word e))=mask32 e /\
 low 32(zext(64-DUTClassMaskConditions.DUTClassMaskConditions.literal_width e)(DUTClassMaskConditions.DUTClassMaskConditions.literal_word e))=literal32 e.
Lemma all_padded:List.Forall padded_facts DUTClassMaskConditions.DUTClassMaskConditions.entries0.
Proof. vm_compute;repeat constructor. Qed.
Theorem selected_pattern {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)e:List.In e DUTClassMaskConditions.DUTClassMaskConditions.entries0 ->
 is_zero(Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(mask32 e)=literal32 e.
Proof.
 move=> Member Active.
 have[MB[MS[LB[LS[MaskSize[LiteralSize[Mask64[Literal64[MaskLow LiteralLow]]]]]]]]]:=proj1(List.Forall_forall _ _)all_padded e Member.
 have MaskNode:=DUTClassMaskConditions.DUTClassMaskConditions.node_equation view false e _ _ Member ltac:(left;reflexivity).
 have CompareNode:=DUTClassMaskConditions.DUTClassMaskConditions.node_equation view false e _ _ Member ltac:(right;left;reflexivity).
 have Match:=DecoderMaskSelectedLow.DecoderMaskSelectedLow.selected_mask_low choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(DUTClassMaskConditions.DUTClassMaskConditions.mask_node e)(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)48390%num 64 32(DUTClassMaskConditions.DUTClassMaskConditions.mask_width e)(DUTClassMaskConditions.DUTClassMaskConditions.mask_word e)(DUTClassMaskConditions.DUTClassMaskConditions.literal_width e)(DUTClassMaskConditions.DUTClassMaskConditions.literal_word e)
 (erefl true)(leq_trans MB(erefl true:32<=64))MS(leq_trans LB(erefl true:32<=64))LS(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.raw_type view)MaskNode CompareNode Active.
 by rewrite MaskLow LiteralLow in Match.
Qed.
Theorem pattern_selected {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)e:List.In e DUTClassMaskConditions.DUTClassMaskConditions.entries0 ->
 andB(low 32(Store.acc 48390%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))(mask32 e)=literal32 e ->
 Store.acc(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true].
Proof.
 move=> Member Pattern.
 have[MB[MS[LB[LS[MaskSize[LiteralSize[Mask64[Literal64[MaskLow LiteralLow]]]]]]]]]:=proj1(List.Forall_forall _ _)all_padded e Member.
 have MaskNode:=DUTClassMaskConditions.DUTClassMaskConditions.node_equation view false e _ _ Member ltac:(left;reflexivity).
 have CompareNode:=DUTClassMaskConditions.DUTClassMaskConditions.node_equation view false e _ _ Member ltac:(right;left;reflexivity).
 apply(DecoderMaskSelectedLow.DecoderMaskSelectedLow.guard_from_mask_low choices phase[::](ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(DUTClassMaskConditions.DUTClassMaskConditions.mask_node e)(DUTClassMaskConditions.DUTClassMaskConditions.condition_node e)48390%num 64(DUTClassMaskConditions.DUTClassMaskConditions.mask_width e)(DUTClassMaskConditions.DUTClassMaskConditions.mask_word e)(DUTClassMaskConditions.DUTClassMaskConditions.literal_width e)(DUTClassMaskConditions.DUTClassMaskConditions.literal_word e)
 (leq_trans MB(erefl true:32<=64))MS(leq_trans LB(erefl true:32<=64))LS(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.raw_type view)MaskNode CompareNode).
 rewrite Mask64 Literal64 (DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 _ _ MaskSize)Pattern. reflexivity.
Qed.
End DUTMemoryFURowSemantics.
