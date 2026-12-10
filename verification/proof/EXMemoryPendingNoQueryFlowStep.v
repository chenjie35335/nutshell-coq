From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingQueryFlowStep EXMemoryPendingIdleFlowStep EXMemoryPendingOutputFlowStep EXMemoryPendingEmptyBusyFlowStep EXMemoryPendingCacheFlowStep.
Module EXMemoryPendingNoQueryFlowStep.
Lemma cpu_credit_decidable cache:EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache \/ ~EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.cpu_credit cache.
Proof.
 destruct cache as[c|].
 - case Eq:(LoCircuit.LoCircuit.fit(Fuint 2)(Store.acc 7258%num(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store c))==from_nat 2 0).
   + left. exists c. split;first reflexivity. exact(eqP Eq).
   + right. move=>[d[Same Chosen]]. injection Same as Same. subst d. rewrite Chosen eqxx in Eq. discriminate Eq.
 - right. move=>[d[Same _]]. discriminate Same.
Qed.
Theorem no_query_preserves_flow q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs after_phase after_inputs after_states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous edge_inputs states)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices after_phase states after_inputs after_states):
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some states ->
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output ->query=None ->
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output).
Proof.
 move=> Whole Initialize Along Run History Old Empty.
 case Zero:(is_zero(Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - have Word:Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 0.
   { have Z:=@is_zero_zeros _ Zero. rewrite(@EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.inner_width _ _ _ _ _ _ Old)in Z. exact Z. }
   case Capture:(is_zero(Store.acc 3729%num(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   + exact(EXMemoryPendingIdleFlowStep.EXMemoryPendingIdleFlowStep.idle_preserves_flow q choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query output phase previous edge_inputs after_phase after_inputs after_states view after Initialize History Old Word Capture).
   + exact(EXMemoryPendingQueryFlowStep.EXMemoryPendingQueryFlowStep.query_capture_preserves_flow q choices inputs initial sample samples future k states tokens stores entry labels cache query output phase previous edge_inputs after_phase after_inputs after_states view after Whole Initialize Along Run History Old Capture).
 - destruct output as[c|]eqn:Output.
   + exact(EXMemoryPendingOutputFlowStep.EXMemoryPendingOutputFlowStep.output_preserves_flow q choices (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)) initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query(Some c)phase previous edge_inputs after_phase after_inputs after_states view after c Initialize History Old(erefl _)).
   + have[CPU|NoCPU]:=cpu_credit_decidable cache.
     * exact(EXMemoryPendingCacheFlowStep.EXMemoryPendingCacheFlowStep.cache_cpu_preserves_flow q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query None phase previous edge_inputs after_phase after_inputs after_states view after History Old CPU).
     * exact(EXMemoryPendingEmptyBusyFlowStep.EXMemoryPendingEmptyBusyFlowStep.empty_busy_preserves_flow q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)k states tokens stores entry labels cache query None phase previous edge_inputs after_phase after_inputs after_states view after History Old Zero Empty(erefl _)NoCPU).
Qed.
Print Assumptions no_query_preserves_flow.
End EXMemoryPendingNoQueryFlowStep.
