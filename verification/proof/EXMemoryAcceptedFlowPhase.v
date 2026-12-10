From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowRun MemoryQueueAcceptedReportConditions DUTLSUResponseRoute EXMemoryBackendRequestClient.
Module EXMemoryAcceptedFlowPhase.
Theorem accepted_flow_phase q choices initial whole k states tokens stores entry labels cache query output p0 p1 older i0 previous i1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 states):
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)tokens entry cache query output ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc 1068%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false /\ EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache /\
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2 /\query=None /\output=None /\Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false].
Proof.
 move=> History Flow Accepted.
 have[Response Flags]:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 previous i1 states before after Accepted.
 change(is_zero(Store.acc 1808%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=false)in Response.
 rewrite(DUTLSUResponseRoute.DUTLSUResponseRoute.report_fire_is_inner_response after)(DUTLSUResponseRoute.DUTLSUResponseRoute.inner_valid_is_backend_valid after)in Response.
 have Pipeline:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
 have CacheHistory:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipeline.
 have[captured[At[Witness[Fire Chosen]]]]:=EXMemoryBackendRequestClient.EXMemoryBackendRequestClient.backend_has_same_request_client q choices k states tokens stores entry labels cache p1 previous i1 after CacheHistory Response.
 have CPU:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
 { exists captured. split;first exact At. exact Chosen. }
 have Phase:=(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cache_stage _ _ _ _ _ _ Flow)CPU.
 exact(conj Response(conj CPU Phase)).
Qed.
Theorem execute_accepted_flow_phase q choices inputs initial sample samples future states p0 p1 older i0 previous i1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 previous i1 states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2 2 /\ Store.acc 3542%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=[::false] /\
 exists tokens stores entry labels cache,
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)states tokens stores entry labels cache None None /\ EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
Proof.
 move=> Whole Initialize Along Run Accepted.
 have[past[last_inputs[tokens[stores[entry[labels[cache[query[output[view[History Flow]]]]]]]]]]]:=EXMemoryPendingFlowRun.EXMemoryPendingFlowRun.execute_prefix_flow q choices inputs initial sample samples future states Whole Initialize Along Run.
 have Same:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)in Same. injection Same as Same.
 rewrite -Same in Flow.
 have[Response[CPU[Inner[Query[Output Flag]]]]]:=accepted_flow_phase q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)states tokens stores entry labels cache query output p0 p1 older i0 previous i1 before after History Flow Accepted.
 subst query output. split;first exact Inner. split;first exact Flag.
 exists tokens,stores,entry,labels,cache. exact(conj History CPU).
Qed.
Print Assumptions accepted_flow_phase.
Print Assumptions execute_accepted_flow_phase.
End EXMemoryAcceptedFlowPhase.
