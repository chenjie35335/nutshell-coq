From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingCompletedStep DUTLSUFullResponseComplete PipelineResetCoherence EXMemoryRetainedOrigin EXMemoryRetainedOwnerStable PipelineIncompleteNoFlush DUTLSExecIncomplete DUTLSUResponseRoute DUTLSUOuterCompletionRun DUTLSUCompletionRoute DUTLSUCompletionTokenHold DUTLSExecPartialCompletion DUTLSExecPartialResponse DUTLSUResetEquality DUTLSUCompleteConsume.
Module EXMemoryReportCheckerTiming.
Theorem full_response_checker_timing q choices inputs initial sample samples future k states tokens stores entry labels cache query output before_phase older before_inputs previous phase edge_inputs
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices before_phase older before_inputs previous)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)
 next_phase next_inputs next_states
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices next_phase states next_inputs next_states)e id :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Some id else None) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store next)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens))=
 (if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next))then Some id else None).
Proof.
 move=>Whole Initialize Along Run History Entry Captured Slot PreviousIncomplete State Full Response.
 have InnerResponse:is_zero(Store.acc 44946%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false by rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid view).
 have Inner:=DUTLSUFullResponseComplete.DUTLSUFullResponseComplete.full_response_completes view State Full InnerResponse.
 have[Consume WB]:=EXMemoryPendingCompletedStep.EXMemoryPendingCompletedStep.completed_owner_step q choices inputs initial sample samples future k states tokens stores entry labels cache query output before_phase older before_inputs previous phase edge_inputs before view e id Whole Initialize Along Run History Entry Captured Slot PreviousIncomplete Inner.
 split;first exact Consume. split;first exact WB.
 have[_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ next.
 change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store next))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)else None)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next))then Some id else None)).
 rewrite Reset WB. destruct(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next)));reflexivity.
Qed.
Theorem partial_slot_checker_timing q choices inputs initial sample samples future k states tokens stores entry labels cache query output before_phase older before_inputs previous phase edge_inputs
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices before_phase older before_inputs previous)
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)
 next_phase next_inputs next_states
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices next_phase states next_inputs next_states)e id :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0 [::lo_module_0] 0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 entry=Some e ->
 EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id ->EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some id ->
 is_zero(Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 3 ->
 Store.acc 45304%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 Store.acc 8256%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Some id else None) /\
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k.+1(ActualRegisterLane.ActualRegisterLane.lane_store next)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens))=
 (if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next))then Some id else None).
Proof.
 move=>Whole Initialize Along Run History Entry Captured Slot PreviousIncomplete State Partial.
 have Inner:=DUTLSExecPartialCompletion.DUTLSExecPartialCompletion.partial_slot_completes view State Partial.
 have[Consume WB]:=EXMemoryPendingCompletedStep.EXMemoryPendingCompletedStep.completed_owner_step q choices inputs initial sample samples future k states tokens stores entry labels cache query output before_phase older before_inputs previous phase edge_inputs before view e id Whole Initialize Along Run History Entry Captured Slot PreviousIncomplete Inner.
 split;first exact Consume. split;first exact WB.
 have[_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ next.
 change((if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store next))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)else None)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next))then Some id else None)).
 rewrite Reset WB. destruct(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next)));reflexivity.
Qed.
Theorem trace_checker_two q choices initial whole k states tokens stores entry labels cache query output older inputs next_inputs next_states last_inputs last_states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older inputs states)
 (next:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)states next_inputs next_states)
 (last:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+2)next_states last_inputs last_states)id :
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)=(if is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))then Some id else None) ->
 ~~is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store last))=
 (is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view)) && is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next))).
Proof.
 move=>History WB.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin) _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Next:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_preserves_slot_validity choices _ _ _ _ _ _ _ view next k tokens Valid.
 have Last:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_preserves_slot_validity choices _ _ _ _ _ _ _ next last k.+1 _ Next.
 destruct Last as[_[_ Checker]].
 change(EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied(if is_zero(Store.acc 7922%num(ActualRegisterLane.ActualRegisterLane.lane_store next))then EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)else None)= ~~is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store last)))in Checker.
 have[_ Reset]:=PipelineResetCoherence.PipelineResetCoherence.pipeline_reset_equal choices _ _ _ _ next.
 rewrite Reset WB in Checker. symmetry.
 destruct(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store view))),(is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store next)));exact Checker.
Qed.
Print Assumptions full_response_checker_timing.
Print Assumptions partial_slot_checker_timing.
Print Assumptions trace_checker_two.
End EXMemoryReportCheckerTiming.
