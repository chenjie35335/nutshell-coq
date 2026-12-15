From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require DUTLoadFormatGuards MemoryReceiptLDInstructionWidth DecoderMaskDisjoint EXMemoryTraceQueueLegal.
Module MemoryReceiptNarrowFunction.





Definition function_or_disjoint(kind:DUTLoadFormatGuards.DUTLoadFormatGuards.kind) descriptor:=
 (DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag descriptor==DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)||
 (andB(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal descriptor)MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask!=andB(MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.literal(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind))(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)).
Lemma function_or_disjoint_table kind:all(function_or_disjoint kind)DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors=true.
Proof. destruct kind;vm_compute;reflexivity. Qed.
Lemma ld_mask_width:size MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask= 32.
Proof. vm_compute. reflexivity. Qed.
Theorem actual_narrow_descriptor_function(kind:DUTLoadFormatGuards.DUTLoadFormatGuards.kind) descriptor word:
 List.In descriptor DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal descriptor ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)word ->DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag descriptor=DUTLoadFormatGuards.DUTLoadFormatGuards.code kind.
Proof.
 move=>Member DUTPattern LDPattern.
 case Equal:(DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag descriptor==DUTLoadFormatGuards.DUTLoadFormatGuards.code kind);first by move/eqP:Equal.
 have Certificate:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
  _ _ _ _ (function_or_disjoint_table kind) Member.
 unfold function_or_disjoint in Certificate. rewrite Equal /= in Certificate.
 have MaskWidth:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member
  _ _ _ _ MemoryReceiptLDInstructionWidth.MemoryReceiptLDInstructionWidth.dut_masks_size_table Member.
 move/eqP:MaskWidth=>MaskWidth.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.mask
  (size_low _ _)MaskWidth ld_mask_width.
 unfold MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern in LDPattern. rewrite DUTPattern LDPattern in Cross.
 rewrite Cross eqxx in Certificate. discriminate Certificate.
Qed.
Theorem same_actual_narrow_receipt_function(kind:DUTLoadFormatGuards.DUTLoadFormatGuards.kind) q choices inputs initial k states tokens stores entry labels cache query output captured owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 List.In(Some captured)labels ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->stores owner=Some issue ->
 MemoryOrdinaryLoadInstruction.MemoryOrdinaryLoadInstruction.pattern(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind)(Store.acc 8378%num issue) ->
 LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc 8336%num issue)=from_nat 7(DUTLoadFormatGuards.DUTLoadFormatGuards.code kind).
Proof.
 move=>Initialize Along History Member Token Recorded Pattern.
 have[other[actual[descriptor[OtherToken[OtherRecorded[Descriptor[Function[ActualPattern Width]]]]]]]]:=
  EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_legal_labels q choices inputs initial k states tokens stores entry labels cache query output Initialize Along History captured Member.
 have Same:other=owner by congruence. subst other.
 have Same:actual=issue by congruence. subst actual.
 by rewrite Function(actual_narrow_descriptor_function kind descriptor(Store.acc 8378%num issue)Descriptor ActualPattern Pattern).
Qed.
Print Assumptions same_actual_narrow_receipt_function.
End MemoryReceiptNarrowFunction.
