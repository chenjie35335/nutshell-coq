From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RVCInstructionPatterns DUTRVCImmediateInterpretation DUTRVCImmediateBitPatterns DUTDecodedInstructionSources DUTInstructionReadIndices DUTRawRegisterSource ReferenceBitwiseGuardExclusionBindings ReferenceSLLWGuardExclusion CRegisterAddReferenceExclusion ReferenceInstructionNormalization DecoderMaskProjection DUTBitwiseFunctionSelection.
Module CompressedLDDecodeSelection.







Inductive operation:=CLD|CLDSP.
Definition row op:=match op with CLD=>2|CLDSP=>25 end.
Definition ref_row op:=match op with CLD=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204|CLDSP=>NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778 end.
Definition guard op:=NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ref_row op).
Definition mask op:=NutProof.RVCInstructionPatterns.RVCInstructionPatterns.mask(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)).
Definition literal op:=NutProof.RVCInstructionPatterns.RVCInstructionPatterns.literal(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)).
(* No rd restriction is imposed on DUT decoding, including reserved SP rd0. *)
Definition pattern op word:=literal op==low 64(andB word(mask op)).
Definition source_tag op:=match op with CLD=>6|CLDSP=>9 end.
Definition immediate_tag op:=match op with CLD=>7|CLDSP=>1 end.
Lemma row_bound op:row op<33.
Proof. destruct op;reflexivity. Qed.
Lemma ref_member op:List.In(ref_row op)NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct op;unfold NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;[do 37 right|do 39 right];left;reflexivity. Qed.
Lemma class_guard op word:pattern op word ->NutProof.RVCInstructionPatterns.RVCInstructionPatterns.class_guard(row op)word.
Proof. move=>Match. destruct op;[change(pattern CLD word&&true)|change(pattern CLDSP word&&true)];by rewrite Match. Qed.
Theorem actual_read_tags {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=source_tag op /\NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=0.
Proof.
 move=>Pattern. have Guard:=class_guard op _ Pattern.
 unfold NutProof.DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ false(row_bound op)Guard)(NutProof.RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ true(row_bound op)Guard).
 destruct op;split;reflexivity.
Qed.
Theorem actual_immediate_tag {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 50078%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5(immediate_tag op).
Proof.
 move=>Pattern. rewrite(DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false)NutProof.DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation
 (NutProof.DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate _ _(row_bound op)(class_guard op _ Pattern)). destruct op;reflexivity.
Qed.
Theorem selected_compare {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(NutProof.ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id(ref_row op))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. exact(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(ref_row op)(ref_member op)). Qed.
Theorem active_instruction {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active. have Match:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(ref_row op)view(ref_member op)(selected_compare view op Active).
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
Qed.
Lemma from_low_match op word:andB(low 32 word)(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(ref_row op) ->pattern op word.
Proof.
 move=>Match. unfold pattern.
 have Mask:mask op=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))by destruct op;reflexivity.
 have Literal:literal op=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(ref_row op))by destruct op;reflexivity.
 have Width:size(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op)) = 32 by destruct op;reflexivity.
 rewrite Mask Literal DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Total:size(zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))) = 64 by rewrite size_zext Width.
 have Keep:low 64(zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op)))=zext 32(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))by rewrite -{1}Total low_size.
 rewrite Keep(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))Width)Match eqxx. reflexivity.
Qed.
Theorem selected_raw_pattern {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->pattern op(Store.acc 9773%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active. have Match:=NutProof.ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(ref_row op)view(ref_member op)(selected_compare view op Active). have[_ Decode]:=active_instruction view op Active. rewrite Decode in Match. exact(from_low_match op _ Match). Qed.
Print Assumptions actual_read_tags.
Print Assumptions actual_immediate_tag.
Print Assumptions selected_raw_pattern.
End CompressedLDDecodeSelection.
