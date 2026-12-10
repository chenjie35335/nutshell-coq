From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryPendingQueryEntry EXMemoryPendingQueryCapture EXMemoryQueryCaptureCacheExclusion DUTMemoryQueryAlreadyOutRun DUTLSUInnerStateWidth DUTLSURequestIdleState.
Module EXMemoryPendingQueryFlowStep.
Theorem query_capture_preserves_flow q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs after_phase after_inputs after_states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices after_phase states after_inputs after_states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)
 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output).
Proof.
 move=> Whole Initialize Along Run History OldFlow Active.
 destruct OldFlow as[InnerWidth FinishWidth OldMatches OldOutputMatches Separate QueryStage OutputStage CacheStage IdleStage PartialStage QueryWaitStage Owned].
 have Request:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view Active.
 have Idle:=DUTLSURequestIdleState.DUTLSURequestIdleState.request_requires_idle_state view Request.
 have IdleWord:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
 { have Zero:=@is_zero_zeros _ Idle. rewrite InnerWidth in Zero. exact Zero. }
 have[OldQueryNone[OldOutputNone[OldNoCPU OldFlag]]]:=IdleStage IdleWord.
 pose new_tokens:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens.
 pose new_entry:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry.
 pose new_cache:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache.
 pose new_query:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query.
 pose new_output:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output.
 change(EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)new_tokens new_entry new_cache new_query new_output).
 have NewOutputNone:new_output=None.
 { unfold new_output,EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output. rewrite OldQueryNone OldOutputNone.
   case(is_zero(Store.acc 3554%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));
   case(is_zero(Store.acc 3724%num(LoCircuit.LoCircuit.current_values(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))));reflexivity. }
 have NewNoCPU:~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit new_cache.
 { exact(EXMemoryQueryCaptureCacheExclusion.EXMemoryQueryCaptureCacheExclusion.capture_no_new_cpu_credit q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History OldOutputNone OldNoCPU Active). }
 have InnerCarry:=DUTLSUInnerStateFrame.DUTLSUInnerStateFrame.current_carry choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTLSUInnerStateBindings.DUTLSUInnerStateBindings.InnerState.
 change(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 45243%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in InnerCarry.
 have FlagCarry:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_carry choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 change(Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=Store.acc 3542%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))in FlagCarry.
 have FlagNext:=DUTMemoryQueryAlreadyOutRun.DUTMemoryQueryAlreadyOutRun.query_none_false_next_false q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view History OldQueryNone OldFlag.
 have FlagAfter:Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
 { rewrite FlagCarry. exact FlagNext. }
 have InnerAfterWidth:=DUTLSUInnerStateWidth.DUTLSUInnerStateWidth.current_width_two choices phase after_phase previous edge_inputs states after_inputs after_states view after.
 have FlagAfterWidth:=DUTMemoryQueryAlreadyOutCarry.DUTMemoryQueryAlreadyOutCarry.current_width choices phase after_phase previous edge_inputs states after_inputs after_states view after DUTMemoryQueryAlreadyOutBindings.DUTMemoryQueryAlreadyOutBindings.AlreadyOut.
 have NewMatches:EXMemoryPendingQueryCorrespondence.EXMemoryPendingQueryCorrespondence.corresponds new_entry new_query.
 { move=> c At.
   exact(EXMemoryPendingQueryCapture.EXMemoryPendingQueryCapture.fresh_query_same_report_capture q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs view c History Active At). }
 have NewQueryOne:forall c,new_query=Some c ->Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 1.
 { move=> c At.
   have [id [e [QMeta [QToken [QCycle [QSource [QCToken [QCCycle [QCSource [QNextEX [QNextWB QMode]]]]]]]]]]]:=EXMemoryPendingQueryEntry.EXMemoryPendingQueryEntry.captured_query_enters_same_owner q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs view c Whole Initialize Along Run History Active At.
   rewrite InnerCarry. exact QMode. }
 have NewOwned:forall c,new_query=Some c ->exists id,EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token c=Some id /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token new_tokens=Some id /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.wb_token new_tokens=None.
 { move=> c At.
   have [id [e [QMeta [QToken [QCycle [QSource [QCToken [QCCycle [QCSource [QNextEX [QNextWB QMode]]]]]]]]]]]:=EXMemoryPendingQueryEntry.EXMemoryPendingQueryEntry.captured_query_enters_same_owner q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs view c Whole Initialize Along Run History Active At.
   exists id. exact(conj QCToken(conj QNextEX QNextWB)). }
 constructor.
 - exact InnerAfterWidth.
 - exact FlagAfterWidth.
 - exact NewMatches.
 - move=> c At. rewrite NewOutputNone in At. discriminate At.
 - right. exact NewOutputNone.
 - move=> c At. left. exact(NewQueryOne c At).
 - move=> c At. rewrite NewOutputNone in At. discriminate At.
 - move=> Credit. exact(False_rect _(NewNoCPU Credit)).
 - move=> Mode.
   have EmptyQuery:new_query=None.
   { case At:new_query=>[c|];last reflexivity.
     have One:=NewQueryOne c At. rewrite One in Mode. discriminate Mode. }
   exact(conj EmptyQuery(conj NewOutputNone(conj NewNoCPU FlagAfter))).
 - move=> Mode.
   have EmptyQuery:new_query=None.
   { case At:new_query=>[c|];last reflexivity.
     have One:=NewQueryOne c At. rewrite One in Mode. discriminate Mode. }
   exact(conj EmptyQuery(conj NewOutputNone(conj NewNoCPU FlagAfter))).
 - move=> Mode. exact(conj NewOutputNone(conj NewNoCPU FlagAfter)).
 - exact NewOwned.
Qed.
Print Assumptions query_capture_preserves_flow.
End EXMemoryPendingQueryFlowStep.
