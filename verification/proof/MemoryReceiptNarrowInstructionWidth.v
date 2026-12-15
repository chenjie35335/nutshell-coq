From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceNarrowLoadDataShape DUTLoadFormatGuards ReferenceMemoryLBImmediate ReferenceMemoryLHImmediate ReferenceMemoryLWImmediate ReferenceMemoryLBUImmediate ReferenceMemoryLHUImmediate ReferenceMemoryLWUImmediate ReferenceMemoryLDImmediate ReferenceMemoryWidthFromMask DecoderMaskDisjoint EXMemoryTraceQueueLegal.
Module MemoryReceiptNarrowInstructionWidth.





Definition refrow(k:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind):=match k with
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedByte=>ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_row
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedHalf=>ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_row
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.SignedWord=>ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedByte=>ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_row
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedHalf=>ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_row
|NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.UnsignedWord=>ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_row end.
Lemma ref_member k:List.In(refrow k)NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
Proof. destruct k.
 - exact ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_member.
 - exact ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_member.
 - exact ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_member.
 - exact ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_member.
 - exact ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_member.
 - exact ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_member.
Qed.
Lemma ref_mask k:NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(refrow k)=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma ref_literal k:NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal(refrow k)=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.literal(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code k).
Proof. destruct k;vm_compute;reflexivity. Qed.

Lemma dut_masks_size_table:all(fun d=>size(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask d)== 32)NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma narrow_reference_width kind:NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width(refrow kind)=NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.width kind.
Proof. destruct kind;vm_compute;reflexivity. Qed.
Lemma narrow_reference_mask_size kind:size(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(refrow kind))= 32.
Proof. destruct kind;vm_compute;reflexivity. Qed.
Theorem actual_narrow_descriptor_width kind descriptor word:
 List.In descriptor NutProof.DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 andB(low 32 word)(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal descriptor ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)word ->NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor=NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.width kind.
Proof.
 move=>Member DUTPattern LDPattern.
 case Equal:(NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor==NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.width kind);first by move/eqP:Equal.
 exfalso.
 have Different:NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width (refrow kind)<>NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor.
 { move=>Same. have SameWidth:NutProof.ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor=NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.width kind by rewrite -Same narrow_reference_width.
   rewrite SameWidth eqxx in Equal. discriminate Equal. }
 have Disjoint:=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.different_width_masks descriptor (refrow kind) Member (ref_member kind) Different.
 have MaskSize:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ dut_masks_size_table Member.
 move/eqP:MaskSize=>MaskSize.
 have ReferencePattern:andB(low 32 word)(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask (refrow kind))=NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal (refrow kind).
 { rewrite ref_mask ref_literal. exact LDPattern. }
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)(NutProof.ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask (refrow kind))(size_low _ _)MaskSize (narrow_reference_mask_size kind).
 rewrite DUTPattern ReferencePattern in Cross. rewrite Cross eqxx in Disjoint. discriminate Disjoint.
Qed.
Theorem same_actual_narrow_receipt_width(kind:NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.kind) q choices inputs initial k states tokens stores entry labels cache query output captured owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 List.In(Some captured)labels ->NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->stores owner=Some issue ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern(NutProof.DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)(Store.acc 8378%num issue) ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7(NutProof.ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.width kind).
Proof.
 move=>Initialize Along Trace Member Token Recorded LDPattern.
 have[other[actual[descriptor[OtherToken[OtherRecorded[Descriptor[Function[Pattern Width]]]]]]]]:=
 EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_legal_labels q choices inputs initial k states tokens stores entry labels cache query output Initialize Along Trace captured Member.
 have Same:other=owner by congruence. subst other.
 have Same:actual=issue by congruence. subst actual.
 rewrite Width(actual_narrow_descriptor_width kind descriptor(Store.acc 8378%num issue)Descriptor Pattern LDPattern). reflexivity.
Qed.
End MemoryReceiptNarrowInstructionWidth.
Print Assumptions MemoryReceiptNarrowInstructionWidth.same_actual_narrow_receipt_width.
