From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution DUTMemoryRequestPipelineSuccessfulNoFault DUTMemoryRequestPipelineControl DUTLSUPFRoute.
From NutProof Require EXMemoryPendingMissNoHit DUTMemoryWalkerMissPredecessor DUTMemoryQueryCaptureIdle EXMemorySurvivingQueryHitHold EXMemorySurvivingQueryADHold DUTMemoryQueryADPredecessor.
From NutProof Require DUTMemoryDirectLaunchRun DUTMemoryQueryEmptyIdleStep DUTLSURequestIdleState.
Module EXMemoryDirectLaunchFaultStep.
Theorem direct_launch_query_empty q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 output=None ->is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 query=None /\is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true.
Proof.
 move=>Initialize Along E Output CPU.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E.
 have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E.
 have[Request[Disabled Bypass]]:=DUTMemoryDirectLaunchRun.DUTMemoryDirectLaunchRun.output_none_cpu_selects_direct q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs view History Output CPU.
 have Zero:=DUTLSURequestIdleState.DUTLSURequestIdleState.request_requires_idle_state view Request.
 have Width:=@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Flow.
 have Mode:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
 { have Bits:=@is_zero_zeros _ Zero. rewrite Width in Bits. exact Bits. }
 have[Query Rest]:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.idle_stage _ _ _ _ _ _ Flow)Mode.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output History.
 have[state[Root[QWidth[OWidth[QCredit OCredit]]]]]:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.current_credits q choices k states tokens stores entry labels cache query output Pipeline.
 rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. injection Root as Equal. subst state.
 change(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view))query)in QCredit.
 unfold EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.valid_credit in QCredit. rewrite Query in QCredit.
 split;first exact Query.
 case Bit:(is_zero(Store.acc 3566%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))in QCredit;first exact Bit.
 destruct QCredit as[c Impossible]. discriminate Impossible.
Qed.
Theorem direct_launch_idle_next_clear q choices inputs initial k previous edge_inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)previous edge_inputs states)tokens stores entry labels cache query output:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output ->
 output=None ->is_zero(Store.acc 269%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 4298%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 3 0 ->
 Store.acc 4298%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 0 /\ Store.acc 4302%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false] /\Store.acc 4300%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::false].
Proof.
 move=>Initialize Along E Output CPU Walk.
 have[Query Empty]:=direct_launch_query_empty q choices inputs initial k previous edge_inputs states view tokens stores entry labels cache query output Initialize Along E Output CPU.
 have[Need Out]:=EXMemoryWalkerPhaseValidity.EXMemoryWalkerPhaseValidity.execution_control_widths q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k previous edge_inputs states view tokens stores entry labels cache query output E.
 exact(DUTMemoryQueryEmptyIdleStep.DUTMemoryQueryEmptyIdleStep.idle_empty_next view Need Out Walk Empty).
Qed.
Print Assumptions direct_launch_query_empty.
Print Assumptions direct_launch_idle_next_clear.
End EXMemoryDirectLaunchFaultStep.
