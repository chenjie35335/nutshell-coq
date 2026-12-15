From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require CompressedMemoryRecordedFunction LoadNarrowResponseFunction LoadNarrowLatchedResponseFormat EXMemoryRequestPipelineOwner.
Module CompressedLoadResponseFunction.
Definition signed_word op:=match op with CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLW|CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.CLWSP=>true|_=>false end.
Theorem actual_response_function op q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output owner issue:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens=Some owner ->stores owner=Some issue ->
 Store.acc 8337%num issue=from_nat 3 1 ->CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.pattern op(Store.acc 8378%num issue) ->
 Store.acc 44954%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 7(CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.function op).
Proof.
 move=>Initialize Along Execution Slot Recorded FU Pattern.
 have Trace:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output Execution.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ Trace.
 have Origin:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.pipeline_origin _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Trace(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 have Idle:=EXMemoryRequestPipelineOwner.EXMemoryRequestPipelineOwner.reached_idle choices inputs initial k(ActualRegisterLane.ActualRegisterLane.lane_store view)Initialize Along Reached.
 have Function:=CompressedMemoryRecordedFunction.CompressedMemoryRecordedFunction.actual_recorded_function choices k states tokens stores Origin owner issue op Recorded FU Pattern.
 have[_ Raw]:=EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_raw_functions choices k states tokens stores Origin(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)owner Slot.
 rewrite Recorded in Raw. cbn[EXFunctionHistory.EXFunctionHistory.field_value]in Raw.
 rewrite(LoadNarrowResponseFunction.LoadNarrowResponseFunction.idle_inner_function view Idle)Raw ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent Function.
 exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 7 _ (size_from_nat 7 _)).
Qed.
End CompressedLoadResponseFunction.
