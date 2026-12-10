From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceMemoryLDImmediate ReferenceMemoryWidthFromMask DecoderMaskDisjoint EXMemoryTraceQueueLegal.
Module MemoryReceiptLDInstructionWidth.
Module D:=DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.
Module R:=ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.
Module W:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.
Module I:=ReferenceMemoryLDImmediate.ReferenceMemoryLDImmediate.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Lemma dut_masks_size_table:all(fun d=>size(W.dut_mask d)==32)D.selectors=true.
Proof. vm_compute. reflexivity. Qed.
Lemma ld_reference_width:R.reference_width I.ld_row= 64.
Proof. vm_compute. reflexivity. Qed.
Lemma ld_reference_mask_size:size(W.ref_mask I.ld_row)= 32.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_ld_descriptor_width descriptor word:
 List.In descriptor D.selectors ->
 andB(low 32 word)(W.dut_mask descriptor)=W.dut_literal descriptor ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 3 word ->R.selected_width descriptor= 64.
Proof.
 move=>Member DUTPattern LDPattern.
 case Equal:(R.selected_width descriptor==64);first by move/eqP:Equal.
 exfalso.
 have Different:R.reference_width I.ld_row<>R.selected_width descriptor.
 { move=>Same. have SameWidth:R.selected_width descriptor= 64 by rewrite -Same ld_reference_width.
   rewrite SameWidth eqxx in Equal. discriminate Equal. }
 have Disjoint:=W.different_width_masks descriptor I.ld_row Member I.ld_member Different.
 have MaskSize:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ dut_masks_size_table Member.
 move/eqP:MaskSize=>MaskSize.
 have ReferencePattern:andB(low 32 word)(W.ref_mask I.ld_row)=W.ref_literal I.ld_row.
 { rewrite I.ld_mask I.ld_literal. exact LDPattern. }
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(W.dut_mask descriptor)(W.ref_mask I.ld_row)(size_low _ _)MaskSize ld_reference_mask_size.
 rewrite DUTPattern ReferencePattern in Cross. rewrite Cross eqxx in Disjoint. discriminate Disjoint.
Qed.
Theorem same_actual_ld_receipt_width q choices inputs initial k states tokens stores entry labels cache query output captured owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
 (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 List.In(Some captured)labels ->J.capture_token captured=Some owner ->stores owner=Some issue ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern 3(Store.acc 8378%num issue) ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(J.capture_write captured)(J.capture_store captured)=from_nat 7 64.
Proof.
 move=>Initialize Along Trace Member Token Recorded LDPattern.
 have[other[actual[descriptor[OtherToken[OtherRecorded[Descriptor[Function[Pattern Width]]]]]]]]:=
 EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_legal_labels q choices inputs initial k states tokens stores entry labels cache query output Initialize Along Trace captured Member.
 have Same:other=owner by congruence. subst other.
 have Same:actual=issue by congruence. subst actual.
 rewrite Width(actual_ld_descriptor_width descriptor(Store.acc 8378%num issue)Descriptor Pattern LDPattern). reflexivity.
Qed.
End MemoryReceiptLDInstructionWidth.
Print Assumptions MemoryReceiptLDInstructionWidth.same_actual_ld_receipt_width.
