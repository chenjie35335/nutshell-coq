From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRetainedOrigin EXMemoryRetainedOwnerStable PipelineIncompleteNoFlush DUTLSExecIncomplete DUTLSUResponseRoute DUTLSUOuterCompletionRun DUTLSUCompletionRoute DUTLSUCompletionTokenHold DUTLSExecPartialCompletion DUTLSExecPartialResponse DUTLSUResetEquality DUTLSUCompleteConsume.
Module EXMemoryPendingCompletedStep.
Theorem completed_owner_step q choices inputs initial sample samples future k states tokens stores entry labels cache query output before_phase older before_inputs previous phase edge_inputs
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices before_phase older before_inputs previous)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)e id :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 45257%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Some id else None).
Proof.
 move=> Whole Initialize Along Run History Entry Captured Slot PreviousIncomplete Inner.
 have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
 have[Flush[EXFlush WBFlush]]:=PipelineIncompleteNoFlush.PipelineIncompleteNoFlush.incomplete_next_no_flush choices before_phase phase older before_inputs previous edge_inputs states before view PreviousIncomplete.
 have[FU Rest]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Initialize Along History Witness Reached Captured Slot Flush.
 have Current:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle _ _ _ _ _ Initialize Along Current.
 have Outer:=DUTLSUCompleteConsume.DUTLSUCompleteConsume.idle_inner_complete view Idle Inner.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Consume:=DUTLSUCompleteConsume.DUTLSUCompleteConsume.complete_token_consumes view tokens id Valid Slot FU Outer.
 split;first exact Consume.
 unfold EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens. cbn[EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token]. rewrite Consume WBFlush. cbn[is_zero]. rewrite andbT Slot. by case(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
Qed.
Print Assumptions completed_owner_step.
End EXMemoryPendingCompletedStep.
