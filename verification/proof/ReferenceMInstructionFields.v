From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require MInstructionFamilyDecode MInstructionSourceFields ReferenceMULGuardExclusion ReferenceADDSourceIndices ReferenceRFStandardDestination ReferenceRFStandardSources DUTBitwiseFunctionSelection DecoderMaskProjection.
Module ReferenceMInstructionFields.
Module D:=MInstructionFamilyDecode.MInstructionFamilyDecode.
Module G:=ReferenceMULGuardExclusion.ReferenceMULGuardExclusion.
Module B:=ReferenceBitwiseGuardExclusionBindings.ReferenceBitwiseGuardExclusionBindings.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Definition row op:=match op with
|D.OpMUL=>B.row_23433
|D.OpMULH=>B.row_23352
|D.OpMULHSU=>B.row_23269
|D.OpMULHU=>B.row_23191
|D.OpDIV=>B.row_23094
|D.OpDIVU=>B.row_23013
|D.OpREM=>B.row_22919
|D.OpREMU=>B.row_22838
|D.OpMULW=>B.row_22754
|D.OpDIVW=>B.row_22654
|D.OpDIVUW=>B.row_22568
|D.OpREMW=>B.row_22472
|D.OpREMUW=>B.row_22386
end.
Definition guard op:=B.guard_id(row op).
Definition data op:VarOrder.T:=match op with
|D.OpMUL=>23502%num
|D.OpMULH=>23421%num
|D.OpMULHSU=>23338%num
|D.OpMULHU=>23260%num
|D.OpDIV=>23163%num
|D.OpDIVU=>23082%num
|D.OpREM=>22988%num
|D.OpREMU=>22907%num
|D.OpMULW=>22823%num
|D.OpDIVW=>22723%num
|D.OpDIVUW=>22637%num
|D.OpREMW=>22541%num
|D.OpREMUW=>22455%num
end.
Lemma member op:List.In(row op)B.all_rows.
Proof. destruct op;unfold row,B.all_rows.
 - do 32 right;left;reflexivity.
 - do 31 right;left;reflexivity.
 - do 30 right;left;reflexivity.
 - do 29 right;left;reflexivity.
 - do 28 right;left;reflexivity.
 - do 27 right;left;reflexivity.
 - do 26 right;left;reflexivity.
 - do 25 right;left;reflexivity.
 - do 24 right;left;reflexivity.
 - do 23 right;left;reflexivity.
 - do 22 right;left;reflexivity.
 - do 21 right;left;reflexivity.
 - do 20 right;left;reflexivity.
Qed.
Lemma mask_identity op:G.mask32(row op)=low 32 D.mask.
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma literal_identity op:G.literal32(row op)=low 32(D.literal op).
Proof. destruct op;vm_compute;reflexivity. Qed.
Lemma pattern_from_low_match op word:
 andB(low 32 word)(low 32 D.mask)=low 32(D.literal op) ->D.pattern op word.
Proof.
 move=>Match.
 have Mask:D.mask=zext 32(low 32 D.mask)by vm_compute.
 have LowMask:low 64 D.mask=D.mask by vm_compute.
 have Literal:D.literal op=zext 32(low 32(D.literal op))by destruct op;vm_compute;reflexivity.
 apply/eqP. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB LowMask Mask.
 rewrite(DUTBitwiseFunctionSelection.DUTBitwiseFunctionSelection.andB_narrow 32 32 word(low 32 D.mask)(size_low _ _))Match -Literal. reflexivity.
Qed.
Theorem active_pattern {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->
 D.pattern op(Store.acc 14936%num(L.lane_store view)).
Proof.
 move=>Active. have Match:=G.selected_pattern(row op)view(member op)Active.
 rewrite mask_identity literal_identity in Match.
 exact(pattern_from_low_match op _ Match).
Qed.
Theorem active_instruction {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->
 is_zero(Store.acc 9772%num(L.lane_store view))=false /\
 is_zero(Store.acc 41233%num(L.lane_store view))=false /\
 Store.acc 14936%num(L.lane_store view)=low 32(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have Pattern:=active_pattern view op Active.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero(Store.acc 9772%num(L.lane_store view)))in Shape.
 - rewrite Shape in Pattern. destruct op;vm_compute in Pattern;discriminate Pattern.
 - case Original:(is_zero(Store.acc 41233%num(L.lane_store view)))in Shape.
   + rewrite Shape in Pattern. destruct op;vm_compute in Pattern;discriminate Pattern.
   + exact(conj Valid(conj Original Shape)).
Qed.
Theorem low_bits {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->
 low 2(Store.acc 14936%num(L.lane_store view))=[::true;true].
Proof. move=>Active. exact(MInstructionSourceFields.MInstructionSourceFields.pattern_low2 op _(active_pattern view op Active)). Qed.
Import ReferenceRFStandardSources.ReferenceRFStandardSources.
Lemma source_member op right:guard op \in map control(rows right)=true.
Proof. destruct op,right;vm_compute;reflexivity. Qed.
Theorem source_field {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states)op right:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->
 Store.acc(output right)(L.lane_store view)=extract(hi right)(lo right)(Store.acc 14936%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid _]:=active_instruction view op Active.
 apply(ReferenceADDSourceIndices.ReferenceADDSourceIndices.normal_actual_field view right(low_bits view op Active)Valid).
 have M:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _(source_member op right).
 apply List.in_map_iff in M as[r[Same RM]]. exists r. split;first exact RM. by rewrite Same.
Qed.
Lemma destination_member op:guard op \in map ReferenceRFStandardSources.ReferenceRFStandardSources.control ReferenceBitwiseDestination.ReferenceBitwiseDestination.rows=true.
Proof. destruct op;vm_compute;reflexivity. Qed.
Theorem destination_field {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states)op:
 is_zero(Store.acc(guard op)(L.lane_store view))=false ->
 Store.acc 15936%num(L.lane_store view)=extract 11 7(Store.acc 9773%num(L.lane_store view)).
Proof.
 move=>Active. have[Valid[_ Instruction]]:=active_instruction view op Active.
 apply(ReferenceRFStandardDestination.ReferenceRFStandardDestination.actual_field view(low_bits view op Active)Valid Instruction).
 have M:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _(destination_member op).
 apply List.in_map_iff in M as[r[Same RM]]. exists r. split;first exact RM. by rewrite Same.
Qed.
Print Assumptions active_pattern.
Print Assumptions active_instruction.
Print Assumptions source_field.
Print Assumptions destination_field.
End ReferenceMInstructionFields.
