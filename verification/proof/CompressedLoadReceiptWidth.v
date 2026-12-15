From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryDecodeSelection MemoryReceiptNarrowInstructionWidth ReferenceMemoryLWImmediate EXMemoryTraceQueueLegal DecoderMaskProjection.
Module CompressedLoadReceiptWidth.




Definition width op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>64|_=>32 end.
Definition index op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW=>16|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD=>18|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP=>15|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>17|_=>16 end.
Definition refrow op:=nth ReferenceMemoryLWImmediate.ReferenceMemoryLWImmediate.lw_row ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors(index op).
Lemma ref_member op:List.In(refrow op)ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selectors.
Proof. destruct op;[do 16 right|do 18 right|do 15 right|do 17 right|do 16 right|do 16 right|do 16 right|do 16 right];left;reflexivity. Qed.
Lemma ref_width op:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width(refrow op)=width op.
Proof. destruct op;move=>Load;try discriminate Load;reflexivity. Qed.
Lemma ref_mask op:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(refrow op)=low 32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.mask op).
Proof. destruct op;move=>Load;try discriminate Load;reflexivity. Qed.
Lemma ref_literal op:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal(refrow op)=low 32(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.literal op).
Proof. destruct op;move=>Load;try discriminate Load;reflexivity. Qed.
Lemma ref_mask_size op:size(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(refrow op))=32.
Proof. destruct op;reflexivity. Qed.
Lemma ref_pattern op word:CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op word ->andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(refrow op))=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_literal(refrow op).
Proof.
 move=>Load /eqP Pattern. have Low:=f_equal(low 32)Pattern.
 rewrite(low_low _ (Logic.eq_refl true:32<=64))DecoderMaskProjection.DecoderMaskProjection.low_andB in Low.
 by rewrite(ref_mask op Load)(ref_literal op Load).
Qed.
Theorem actual_descriptor_width op descriptor word:
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->List.In descriptor DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors ->
 andB(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_literal descriptor ->CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op word ->ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor=width op.
Proof.
 move=>Load Member DUTPattern CPattern.
 case Equal:(ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor==width op);first by move/eqP:Equal.
 exfalso.
 have Different:ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.reference_width(refrow op)<>ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor.
 { move=>Same. have SameWidth:ReferenceMemoryInstructionRowsBindings.ReferenceMemoryInstructionRowsBindings.selected_width descriptor=width op by rewrite -Same(ref_width op Load).
   rewrite SameWidth eqxx in Equal. discriminate Equal. }
 have Disjoint:=ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.different_width_masks descriptor(refrow op)Member(ref_member op)Different.
 have /eqP MaskSize:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ MemoryReceiptNarrowInstructionWidth.MemoryReceiptNarrowInstructionWidth.dut_masks_size_table Member.
 have ReferencePattern:=ref_pattern op word Load CPattern.
 have Cross:=DecoderMaskDisjoint.DecoderMaskDisjoint.andB_cross 32(low 32 word)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.dut_mask descriptor)(ReferenceMemoryWidthFromMask.ReferenceMemoryWidthFromMask.ref_mask(refrow op))(size_low _ _)MaskSize(ref_mask_size op).
 rewrite DUTPattern ReferencePattern in Cross. rewrite Cross eqxx in Disjoint. discriminate Disjoint.
Qed.
Theorem actual_receipt_width op q choices inputs initial k states tokens stores entry labels cache query output captured owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 List.In(Some captured)labels ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->stores owner=Some issue ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) ->
 DUTMemoryReportWidthOwnerStep.DUTMemoryReportWidthOwnerStep.captured_width(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_write captured)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_store captured)=from_nat 7(width op).
Proof.
 move=>Initialize Along Trace Member Token Recorded Load CPattern.
 have[other[actual[descriptor[OtherToken[OtherRecorded[Descriptor[Function[Pattern Width]]]]]]]]:=
 EXMemoryTraceQueueLegal.EXMemoryTraceQueueLegal.same_trace_legal_labels q choices inputs initial k states tokens stores entry labels cache query output Initialize Along Trace captured Member.
 have Same:other=owner by congruence. subst other.
 have Same:actual=issue by congruence. subst actual.
 rewrite Width(actual_descriptor_width op descriptor(Store.acc 8378%num issue)Load Descriptor Pattern CPattern). reflexivity.
Qed.
End CompressedLoadReceiptWidth.
