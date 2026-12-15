From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedLoadReceiptWidth MemoryReceiptNarrowCapturedAlignment MemoryReceiptDoubleCapturedAlignment.
Module CompressedLoadReceiptAlignment.
Definition bits op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLD|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLDSP=>3|_=>2 end.
Theorem actual_receipt_alignment op q choices inputs initial k states tokens stores entry labels cache query output captured owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 List.In(Some captured)labels ->EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner ->stores owner=Some issue ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.is_store op=false ->
 CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) ->
 low(bits op)(DUTMemoryReportAddressOwnerStep.DUTMemoryReportAddressOwnerStep.captured_address captured)=zeros(bits op).
Proof.
 move=>Initialize Along Trace Member Token Recorded Load Pattern.
 have Width:=CompressedLoadReceiptWidth.CompressedLoadReceiptWidth.actual_receipt_width op q choices inputs initial k states tokens stores entry labels cache query output captured owner issue Initialize Along Trace Member Token Recorded Load Pattern.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Queue:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.projects_same_queue _ _ _ _ _ _ _ _ _ Cache.
 have[Age Witness]:=EXMemoryReportQueueWitness.EXMemoryReportQueueWitness.actual_capture_member q choices k states tokens stores entry labels captured Queue Member.
 destruct op;try discriminate Load.
 - exact(MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.witnessed_word_captured_address_aligned choices stores captured Witness Width).
 - exact(MemoryReceiptDoubleCapturedAlignment.MemoryReceiptDoubleCapturedAlignment.witnessed_double_captured_address_aligned choices stores captured Witness Width).
 - exact(MemoryReceiptNarrowCapturedAlignment.MemoryReceiptNarrowCapturedAlignment.witnessed_word_captured_address_aligned choices stores captured Witness Width).
 - exact(MemoryReceiptDoubleCapturedAlignment.MemoryReceiptDoubleCapturedAlignment.witnessed_double_captured_address_aligned choices stores captured Witness Width).
Qed.
End CompressedLoadReceiptAlignment.
