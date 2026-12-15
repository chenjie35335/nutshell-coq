From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CAddiwInstructionClassDecode CRegisterAddReferenceExclusion ReferenceInstructionNormalization ReferenceBitwiseGuardExclusionBindings ReferenceSLLWGuardExclusion DecoderMaskProjection DUTBitwiseFunctionSelection.
Module ReferenceCAddiwSelection.





Definition row:=NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23817.
Lemma row_member:List.In row NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;do 35 right;left;reflexivity. Qed.
Theorem selected_compare {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 23817%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id row)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. exact(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view row row_member). Qed.
Theorem active_instruction {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 23817%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Selected. have Compare:=selected_compare view Selected.
 have Match:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern row view row_member Compare.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. vm_compute in Match;discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. vm_compute in Match;discriminate Match.
Qed.
Lemma from_low_match word:
 andB(low 32 word)(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row ->NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.pattern word.
Proof.
 move=>Match. unfold NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.pattern.
 have Mask:NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.mask=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)by reflexivity.
 have Literal:NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.literal=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32 row)by reflexivity.
 have Width:size(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)=32 by reflexivity.
 rewrite Mask Literal DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Total:size(zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row))=64 by rewrite size_zext Width.
 have Keep:low 64(zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row))=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)by rewrite -{1}Total low_size.
 rewrite Keep(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32 row)Width)Match. reflexivity.
Qed.
Theorem selected_raw_pattern {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 23817%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->NutProof.CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.pattern(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Active. have Match:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern row view row_member(selected_compare view Active).
 have[_ Decode]:=active_instruction view Active. rewrite Decode in Match.
 exact(from_low_match _ Match).
Qed.
Print Assumptions selected_raw_pattern.
End ReferenceCAddiwSelection.
