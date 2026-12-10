From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require CAddiwInstructionClassDecode CRegisterAddReferenceExclusion ReferenceInstructionNormalization ReferenceBitwiseGuardExclusionBindings ReferenceSLLWGuardExclusion DecoderMaskProjection DUTBitwiseFunctionSelection.
Module ReferenceCAddiwSelection.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module G:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.
Module D:=CAddiwInstructionClassDecode.CAddiwInstructionClassDecode.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition row:=B.row_23817.
Lemma row_member:List.In row B.all_rows.
Proof. unfold B.all_rows;do 35 right;left;reflexivity. Qed.
Theorem selected_compare {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 23817%num(L.lane_store view))=false ->
 is_zero(Store.acc(B.guard_id row)(L.lane_store view))=false.
Proof. exact(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view row row_member). Qed.
Theorem active_instruction {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 23817%num(L.lane_store view))=false ->
 is_zero(Store.acc 9772%num(L.lane_store view))=false /\Store.acc 14936%num(L.lane_store view)=Store.acc 9773%num(L.lane_store view).
Proof.
 move=>Selected. have Compare:=selected_compare view Selected.
 have Match:=G.selected_pattern row view row_member Compare.
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(L.lane_store view)=if is_zero(Store.acc 9772%num(L.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(L.lane_store view)then from_nat 32 19 else Store.acc 9773%num(L.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(L.lane_store view)))in Decode.
 - rewrite Decode in Match. vm_compute in Match;discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(L.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. vm_compute in Match;discriminate Match.
Qed.
Lemma from_low_match word:
 andB(low 32 word)(G.mask32 row)=G.literal32 row ->D.pattern word.
Proof.
 move=>Match. unfold D.pattern.
 have Mask:D.mask=zext 32(G.mask32 row)by reflexivity.
 have Literal:D.literal=zext 32(G.literal32 row)by reflexivity.
 have Width:size(G.mask32 row)=32 by reflexivity.
 rewrite Mask Literal DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Total:size(zext 32(G.mask32 row))=64 by rewrite size_zext Width.
 have Keep:low 64(zext 32(G.mask32 row))=zext 32(G.mask32 row)by rewrite -{1}Total low_size.
 rewrite Keep(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(G.mask32 row)Width)Match. reflexivity.
Qed.
Theorem selected_raw_pattern {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc 23817%num(L.lane_store view))=false ->D.pattern(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have Match:=G.selected_pattern row view row_member(selected_compare view Active).
 have[_ Decode]:=active_instruction view Active. rewrite Decode in Match.
 exact(from_low_match _ Match).
Qed.
Print Assumptions selected_raw_pattern.
End ReferenceCAddiwSelection.
