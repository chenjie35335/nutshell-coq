From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTMemoryLegalFunctionRow DUTMemoryInstructionRows DUTRawRegisterIndex ParameterizedRFTransitionCone.
Module DUTMemoryRequestDescriptor.





Lemma low32_fit64 word : low 32(LoCircuit.LoCircuit.fit(Fuint 64)word)=low 32 word.
Proof. rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. exact(@low_low word 32 64 Logic.eq_refl). Qed.
Local Opaque lo_module_0_stmts OX_R.eval_module.
Theorem prefix_request_descriptor choices inputs initial sample samples future final phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs final) :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] 0%num [::] [::] (head (OX_C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] 0%num (sample::samples) initial=Some final ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists descriptor,List.In descriptor DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.selectors /\
 Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.function_tag descriptor) /\
 andB (low 32(Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))
 (zext(32-DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_width descriptor)(DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.mask_bits descriptor))=
 zext(32-DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_width descriptor)(DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.literal_bits descriptor).
Proof.
 intros Whole Initialize Along Run Active.
 have Origin:=DUTMemoryLegalFunctionRow.DUTMemoryLegalFunctionRow.prefix_request_function_row choices inputs initial sample samples future final phase previous edge_inputs view Whole Initialize Along Run Active.
 destruct Origin as [last Origin].
 destruct Origin as [tokens Origin].
 destruct Origin as [stores Origin].
 destruct Origin as [id Origin].
 destruct Origin as [enqueue Origin].
 destruct Origin as [source_store Origin].
 destruct Origin as [selected_guard Origin].
 destruct Origin as [selected_tag Origin].
 destruct Origin as [History [Slot [Earlier [Event [Member [Selected [Function Word]]]]]]].
 have [descriptor [DM [Guard Tag]]]:=DUTMemoryInstructionRows.DUTMemoryInstructionRows.row_for_memory_pair selected_guard selected_tag Member.
 destruct Event as [older [inputs_now [past [origins [source_view [Past [Same Capture]]]]]]].
 subst source_store.
 have DescriptorSelected:is_zero(Store.acc(DUTMemoryInstructionRowsBindings.DUTMemoryInstructionRowsBindings.guard_id descriptor)(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=false by rewrite Guard.
 have Match:=DUTMemoryInstructionRows.DUTMemoryInstructionRows.selected_mask32 source_view descriptor DM DescriptorSelected.
 exists descriptor. split; first exact DM.
 split; first by rewrite Tag.
 rewrite Word low32_fit64 (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view) low32_fit64.
 exact Match.
Qed.
Print Assumptions prefix_request_descriptor.
End DUTMemoryRequestDescriptor.
