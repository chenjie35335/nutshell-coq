From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require RVCInstructionPatterns DUTRVCImmediateInterpretation DUTRVCImmediateBitPatterns DUTDecodedInstructionSources DUTInstructionReadIndices DUTRawRegisterSource ReferenceBitwiseGuardExclusionBindings ReferenceSLLWGuardExclusion CRegisterAddReferenceExclusion ReferenceInstructionNormalization DecoderMaskProjection DUTBitwiseFunctionSelection.
Module CompressedMemoryDecodeSelection.
Inductive operation:=CLW|CLD|CLWSP|CLDSP|CSW|CSD|CSWSP|CSDSP.
Definition row op:=match op with CLW=>1|CLD=>2|CLWSP=>24|CLDSP=>25|CSW=>3|CSD=>4|CSWSP=>31|CSDSP=>32 end.
Definition ref_row op:=match op with CLW=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27167|CLD=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24204|CLWSP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27790|CLDSP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24778|CSW=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_26844|CSD=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_23905|CSWSP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_27562|CSDSP=>ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.row_24549 end.
Definition guard op:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.class_id(ref_row op).
Definition mask op:=RVCInstructionPatterns.RVCInstructionPatterns.mask(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)).
Definition literal op:=RVCInstructionPatterns.RVCInstructionPatterns.literal(RVCInstructionPatterns.RVCInstructionPatterns.at_pattern(row op)).
Definition pattern op word:=literal op==low 64(andB word(mask op)).
Definition source_tag op:=match op with CLW=>6|CLD=>6|CLWSP=>9|CLDSP=>9|CSW=>6|CSD=>6|CSWSP=>9|CSDSP=>9 end.
Definition second_tag op:=match op with CLW=>0|CLD=>0|CLWSP=>0|CLDSP=>0|CSW=>7|CSD=>7|CSWSP=>5|CSDSP=>5 end.
Definition immediate_tag op:=match op with CLW=>6|CLD=>7|CLWSP=>0|CLDSP=>1|CSW=>4|CSD=>5|CSWSP=>2|CSDSP=>3 end.
Definition function op:=match op with CLW=>2|CLD=>3|CLWSP=>2|CLDSP=>3|CSW=>10|CSD=>11|CSWSP=>10|CSDSP=>11 end.
Definition instruction_class op:=match op with CLW=>4|CLD=>4|CLWSP=>4|CLDSP=>4|CSW=>2|CSD=>2|CSWSP=>2|CSDSP=>2 end.
Definition is_store op:=match op with CLW=>false|CLD=>false|CLWSP=>false|CLDSP=>false|CSW=>true|CSD=>true|CSWSP=>true|CSDSP=>true end.
Lemma row_bound op:row op<33.
Proof. destruct op;reflexivity. Qed.
Lemma ref_member op:List.In(ref_row op)ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows.
Proof. destruct op;unfold ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.all_rows;[do 59 right|do 37 right|do 61 right|do 39 right|do 58 right|do 36 right|do 60 right|do 38 right];left;reflexivity. Qed.
Lemma class_guard op word:pattern op word ->RVCInstructionPatterns.RVCInstructionPatterns.class_guard(row op)word.
Proof. move=>Match. destruct op;[change((pattern CLW word&&true)=true)|change((pattern CLD word&&true)=true)|change((pattern CLWSP word&&true)=true)|change((pattern CLDSP word&&true)=true)|change((pattern CSW word&&true)=true)|change((pattern CSD word&&true)=true)|change((pattern CSWSP word&&true)=true)|change((pattern CSDSP word&&true)=true)];by rewrite Match. Qed.
Lemma class_bound op:instruction_class op<16.
Proof. destruct op;reflexivity. Qed.
Theorem actual_read_tags {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->
 DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false false(ActualRegisterLane.ActualRegisterLane.lane_store view)=source_tag op /\DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag false true(ActualRegisterLane.ActualRegisterLane.lane_store view)=second_tag op.
Proof.
 move=>Pattern. have Guard:=class_guard op _ Pattern.
 unfold DUTDecodedInstructionSources.DUTDecodedInstructionSources.rvc_tag,DUTInstructionReadIndices.DUTInstructionReadIndices.rvc_tag,DUTRawRegisterSource.DUTRawRegisterSource.instruction.
 rewrite(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ false(row_bound op)Guard)(RVCInstructionPatterns.RVCInstructionPatterns.class_selects_tag _ _ true(row_bound op)Guard).
 destruct op;split;reflexivity.
Qed.
Theorem actual_immediate_tag {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 pattern op(Store.acc 3388%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) ->Store.acc 50078%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5(immediate_tag op).
Proof.
 move=>Pattern. rewrite(DUTRVCImmediateBitPatterns.DUTRVCImmediateBitPatterns.actual_instruction_tag view false)DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.decode_interpretation
 (DUTRVCImmediateInterpretation.DUTRVCImmediateInterpretation.class_selects_immediate _ _(row_bound op)(class_guard op _ Pattern)). destruct op;reflexivity.
Qed.
Theorem selected_compare {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->is_zero(Store.acc(ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.guard_id(ref_row op))(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof. exact(CRegisterAddReferenceExclusion.CRegisterAddReferenceExclusion.compare_active view(ref_row op)(ref_member op)). Qed.
Theorem active_instruction {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false /\Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 move=>Active. have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(ref_row op)view(ref_member op)(selected_compare view op Active).
 have Decode:=ReferenceInstructionNormalization.ReferenceInstructionNormalization.actual_decode view.
 change(Store.acc 14936%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=if is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then zeros 32 else if ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view)then from_nat 32 19 else Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode.
 case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Decode.
 - rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
 - split;first exact Valid.
   case Blocked:(ReferenceInstructionNormalization.ReferenceInstructionNormalization.blocked(ActualRegisterLane.ActualRegisterLane.lane_store view))in Decode;last exact Decode.
   rewrite Decode in Match. destruct op;vm_compute in Match;discriminate Match.
Qed.
Lemma from_low_match op word:andB(low 32 word)(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(ref_row op) ->pattern op word.
Proof.
 move=>Match. unfold pattern.
 have Mask:mask op=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))by destruct op;reflexivity.
 have Literal:literal op=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.literal32(ref_row op))by destruct op;reflexivity.
 have Width:size(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op)) = 32 by destruct op;reflexivity.
 rewrite Mask Literal DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Total:size(zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))) = 64 by rewrite size_zext Width.
 have Keep:low 64(zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op)))=zext 32(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))by rewrite -{1}Total low_size.
 rewrite Keep(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.mask32(ref_row op))Width)Match eqxx. reflexivity.
Qed.
Theorem selected_raw_pattern {choices phase previous inputs states}(view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->pattern op(Store.acc 9773%num(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof. move=>Active. have Match:=ReferenceSLLWGuardExclusion.ReferenceSLLWGuardExclusion.selected_pattern(ref_row op)view(ref_member op)(selected_compare view op Active). have[_ Decode]:=active_instruction view op Active. rewrite Decode in Match. exact(from_low_match op _ Match). Qed.
Print Assumptions actual_read_tags.
Print Assumptions actual_immediate_tag.
Print Assumptions selected_raw_pattern.
End CompressedMemoryDecodeSelection.
