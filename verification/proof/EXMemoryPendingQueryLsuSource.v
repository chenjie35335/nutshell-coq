From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowInvariant EXMemoryRetainedOwnerStable EXMemoryRetainedOrigin EXMemoryRequestPipelineWitness PipelineEmptyWBTokenNoFlush.
Module EXMemoryPendingQueryLsuSource.
Theorem surviving_query_has_lsu_source q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)c:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->
 EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query=Some c ->
 Store.acc 7967%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 1.
Proof.
 move=> Initialize Along History Old Recorded.
 have[Earlier|[Active[Next New]]]:=EXMemoryRequestPipelineWitness.EXMemoryRequestPipelineWitness.query_cases _ _ _ _ _ Recorded.
 - have[id[Captured[Slot WB]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_owned _ _ _ _ _ _ Old)c Earlier.
   have[e[Entry[Token[Cycle Source]]]]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.query_matches _ _ _ _ _ _ Old)c Earlier.
   have CapturedE:EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token e=Some id by rewrite Token.
   have Witness:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_witness _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
   have Reached:=EXMemoryRetainedOrigin.EXMemoryRetainedOrigin.current_capture_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History e Entry.
   have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
   have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
   have Valid:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens(EXMemoryReportJointWitness.EXMemoryReportJointWitness.source_tokens _ _ _ _ _ Origin)(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have[Flush _]:=PipelineEmptyWBTokenNoFlush.PipelineEmptyWBTokenNoFlush.no_wb_token_no_flush view tokens Valid WB.
   have[One _]:=EXMemoryRetainedOwnerStable.EXMemoryRetainedOwnerStable.owner_preserves_alignment q choices inputs initial k states tokens stores entry labels cache query output phase previous edge_inputs view e id Initialize Along History Witness Reached CapturedE Slot Flush.
   exact One.
 - have Request:=DUTMemoryRequestPipelineControl.DUTMemoryRequestPipelineControl.query_capture_has_cpu_request view Active.
   have Current:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle _ _ _ _ _ Initialize Along Current.
   exact(DUTMemoryLegalRequestOrigin.DUTMemoryLegalRequestOrigin.idle_request_fu_one view Idle Request).
Qed.
Print Assumptions surviving_query_has_lsu_source.
End EXMemoryPendingQueryLsuSource.
