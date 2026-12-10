From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryRetainedOwnerStable EXMemoryRetainedOrigin EXMemoryRequestPipelineWitness PipelineEmptyWBTokenNoFlush EXMemoryPendingFlowRun CSRPendingQueryLsuSource.
Module CSRPendingQueryLiveSource.
Theorem current_query_has_live_ex q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)c:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 query=Some c ->
 is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
Proof.
 move=> Initialize Along History Flow At.
 have[id[Captured[Slot WB]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_owned _ _ _ _ _ _ Flow)c At.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[Valid _]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 rewrite Slot in Valid.
 change(true= ~~is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in Valid.
 case Clear:(is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view)));last reflexivity.
 rewrite Clear in Valid. discriminate Valid.
Qed.
Theorem actual_invalid_ex_query_disabled choices inputs initial sample samples future final phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs final):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 is_zero(Store.acc 8009%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false].
Proof.
 move=> Whole Initialize Along Execute InvalidEX.
 have[past[last_inputs[tokens[stores[entry[labels[cache[query[output[actual[History Flow]]]]]]]]]]]:=EXMemoryPendingFlowRun.EXMemoryPendingFlowRun.execute_prefix_flow MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices inputs initial sample samples future final Whole Initialize Along Execute.
 have EqualState:ActualFlatEdgeView.ActualFlatEdgeView.view_state view=ActualFlatEdgeView.ActualFlatEdgeView.view_state actual.
 { have Root:=ActualFlatEdgeView.ActualFlatEdgeView.view_root actual. rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. exact(Some_inj Root). }
 have Same:ActualRegisterLane.ActualRegisterLane.lane_store view=ActualRegisterLane.ActualRegisterLane.lane_store actual.
 { unfold ActualRegisterLane.ActualRegisterLane.lane_store. by rewrite EqualState. }
 rewrite Same in InvalidEX|-*.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have[state[Root[Width[Other[Credit Output]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have State:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state actual.
 { have R:=ActualFlatEdgeView.ActualFlatEdgeView.view_root actual. rewrite Root in R. exact(Some_inj R). }
 subst state.
 change(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store actual))query)in Credit.
 case Zero:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store actual))).
 - have Word:=is_zero_zeros Zero. by rewrite Width in Word.
 - unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in Credit. rewrite Zero in Credit.
   destruct Credit as[c At].
   have One:=current_query_has_live_ex _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ actual c Initialize Along History Flow At.
   rewrite InvalidEX in One. discriminate One.
Qed.
Print Assumptions current_query_has_live_ex.
Print Assumptions actual_invalid_ex_query_disabled.
End CSRPendingQueryLiveSource.
