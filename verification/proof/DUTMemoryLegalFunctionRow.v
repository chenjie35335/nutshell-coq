From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion.
From NutProof Require DUTMemoryLegalRequestOrigin DUTMemoryFunctionSelectedInput DUTLSULegalInputRun DUTRawRegisterIndex.
Module DUTMemoryLegalFunctionRow.




Local Opaque lo_module_0_stmts OX_R.eval_module.
Theorem prefix_request_function_row choices inputs initial sample samples future final phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs final) :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 OX_R.eval_module choices OX_F.Initial 1 [::lo_module_0] 0%num [::] [::] (head (OX_C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) true=Some initial ->
 lo_assumptions_along choices inputs ->
 OX_R.execute_samples choices 0 [::lo_module_0] 0%num (sample::samples) initial=Some final ->
 is_zero(Store.acc 105%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 exists last tokens stores id enqueue source_store selected_guard selected_tag,
 EXFunctionHistory.EXFunctionHistory.origin_history choices last final tokens stores /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id /\
 enqueue < id /\
 DUTQueuePacketOriginWitness.DUTQueuePacketOriginWitness.capture_event choices enqueue false source_store /\
 List.In(selected_guard,selected_tag) DUTMemoryFunctionSelection.DUTMemoryFunctionSelection.memory_rows /\
 is_zero(Store.acc selected_guard source_store)=false /\
 Store.acc 7966%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7 selected_tag /\
 Store.acc 7678%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 3388%num source_store).
Proof.
 intros Whole Initialize Along Run Active.
 have [last [tokens [stores [id [enqueue [source_store [History [Slot [Earlier [Event [Legal [Word [Function [InputFU FUOne]]]]]]]]]]]]]]:=
 DUTMemoryLegalRequestOrigin.DUTMemoryLegalRequestOrigin.prefix_request_origin choices inputs initial sample samples future final phase previous edge_inputs view Whole Initialize Along Run Active.
 have SourceEvent:=Event.
 destruct Event as [older [inputs_now [past [origins [source_view [Past [Same Capture]]]]]]].
 subst source_store.
 have Different:=DUTLSULegalInputRun.DUTLSULegalInputRun.legal_instruction_non_atomic choices _ Legal.
 rewrite Word EXLSUNonAtomicFunction.EXLSUNonAtomicFunction.low7_fit64
 (DUTRawRegisterIndex.DUTRawRegisterIndex.raw_instruction_0 source_view)
 EXLSUNonAtomicFunction.EXLSUNonAtomicFunction.low7_fit64 in Different.
 have SourceFU:LoCircuit.LoCircuit.fit(Fuint 3)(Store.acc 3347%num(ActualRegisterLane.ActualRegisterLane.lane_store source_view))=from_nat 3 1.
 { rewrite -InputFU. exact FUOne. }
 have [selected_guard [selected_tag [Member [Selected Value]]]]:=DUTMemoryFunctionSelectedInput.DUTMemoryFunctionSelectedInput.input_lsu_selected_row source_view Different SourceFU.
 exists last,tokens,stores,id,enqueue,(ActualRegisterLane.ActualRegisterLane.lane_store source_view),selected_guard,selected_tag.
 split; first exact History.
 split; first exact Slot.
 split; first exact Earlier.
 split; first exact SourceEvent.
 split; first exact Member.
 split; first exact Selected.
 split; last exact Word.
 by rewrite Function Value.
Qed.
Print Assumptions prefix_request_function_row.
End DUTMemoryLegalFunctionRow.
