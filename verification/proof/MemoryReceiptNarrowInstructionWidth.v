From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceNarrowLoadDataShape DUTLoadFormatGuards ReferenceMemoryLBImmediate ReferenceMemoryLHImmediate ReferenceMemoryLWImmediate ReferenceMemoryLBUImmediate ReferenceMemoryLHUImmediate ReferenceMemoryLWUImmediate ReferenceMemoryLDImmediate ReferenceMemoryWidthFromMask DecoderMaskDisjoint EXMemoryTraceQueueLegal.
Module MemoryReceiptNarrowInstructionWidth.
Module D:=DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.
Module R:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module W:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.
Module K:=DUTLoadFormatGuards.DUTLoadFormatGuards.
Module S:=ReferenceNarrowLoadDataShape.ReferenceNarrowLoadDataShape.
Definition refrow(k:K.kind):=match k with
|K.SignedByte=>ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_row
|K.SignedHalf=>ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_row
|K.SignedWord=>ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row
|K.UnsignedByte=>ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_row
|K.UnsignedHalf=>ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_row
|K.UnsignedWord=>ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_row end.
Lemma ref_member k:List.In(refrow k)R.selectors.
Proof. destruct k.
 - exact ReferenceMemoryLBImmediate.ReferenceMemoryLBImmediate.lb_member.
 - exact ReferenceMemoryLHImmediate.ReferenceMemoryLHImmediate.lh_member.
 - exact ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_member.
 - exact ReferenceMemoryLBUImmediate.ReferenceMemoryLBUImmediate.lbu_member.
 - exact ReferenceMemoryLHUImmediate.ReferenceMemoryLHUImmediate.lhu_member.
 - exact ReferenceMemoryLWUImmediate.ReferenceMemoryLWUImmediate.lwu_member.
Qed.
Lemma ref_mask k:W.ref_mask(refrow k)=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask.
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma ref_literal k:W.ref_literal(refrow k)=MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.literal(K.code k).
Proof. destruct k;vm_compute;reflexivity. Qed.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Lemma dut_masks_size_table:all(fun d=>size(W.dut_mask d)== 32)D.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma narrow_reference_width kind:R.reference_width(refrow kind)=S.width kind.
Proof. destruct kind;vm_compute;reflexivity. Qed.
Lemma narrow_reference_mask_size kind:size(W.ref_mask(refrow kind))= 32.
Proof. destruct kind;vm_compute;reflexivity. Qed.
Theorem actual_narrow_descriptor_width kind descriptor word:
 List.In descriptor D.selectors ->
 andB(low 32 word)(W.dut_mask descriptor)=W.dut_literal descriptor ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern(K.code kind)word ->R.selected_width descriptor=S.width kind.
Proof.
 move=>Member DUTPattern LDPattern.
 case Equal:(R.selected_width descriptor==S.width kind);first by move/eqP:Equal.
 exfalso.
 have Different:R.reference_width (refrow kind)<>R.selected_width descriptor.
 { move=>Same. have SameWidth:R.selected_width descriptor=S.width kind by rewrite -Same narrow_reference_width.
   rewrite SameWidth eqxx in Equal. discriminate Equal. }
 have Disjoint:=W.different_width_masks descriptor (refrow kind) Member (ref_member kind) Different.
 have MaskSize:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ dut_masks_size_table Member.
 move/eqP:MaskSize=>MaskSize.
 have ReferencePattern:andB(low 32 word)(W.ref_mask (refrow kind))=W.ref_literal (refrow kind).
 { rewrite ref_mask ref_literal. exact LDPattern. }
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(W.dut_mask descriptor)(W.ref_mask (refrow kind))(size_low _ _)MaskSize (narrow_reference_mask_size kind).
 rewrite DUTPattern ReferencePattern in Cross. rewrite Cross eqxx in Disjoint. discriminate Disjoint.
Qed.
Theorem same_actual_narrow_receipt_width(kind:K.kind) q choices inputs initial k states tokens stores entry labels cache query output captured owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 List.In(Some captured)labels ->J.capture_token captured=Some owner ->stores owner=Some issue ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern(K.code kind)(Store.acc 8378%num issue) ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(J.capture_write captured)(J.capture_store captured)=from_nat 7(S.width kind).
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
