From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowRun MemoryQueueExecutionEvents EXMemoryReferenceSupportedCapacityV2.
Module EXMemoryReferenceSupportedEdgeRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma execute_tail_edge q choices initial whole future remaining:forall prefix k older edge_inputs states tokens stores entry labels cache query output final
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states),
 whole=prefix++remaining++future ->size prefix=k.+1 ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some states ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1[::lo_module_0]0%num[::]older edge_inputs false=Some states ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1[::lo_module_0]0%num remaining states=Some final ->
 exists last past last_inputs tokens stores entry labels cache query output,
 exists last_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle last)past last_inputs final,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole last past last_inputs final last_view tokens stores entry labels cache query output /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle last)1[::lo_module_0]0%num[::]past last_inputs false=Some final /\ last.+1=size prefix+size remaining.
Proof.
 induction remaining as[|sample remaining IH];intros prefix k older edge_inputs states tokens stores entry labels cache query output final view Whole Length PrefixRun Execution EvaluateCurrent Run.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final.
   exists k,older,edge_inputs,tokens,stores,entry,labels,cache,query,output,view. split;first exact Execution. split;first exact EvaluateCurrent. by rewrite addn0 Length.
 - have[next[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[after _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining++future by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(prefix++[::sample])initial=Some next.
   { rewrite LoFormalCircuit.LoFormalCircuit.execute_samples_append PrefixRun add0n Length. cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have Reached:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k.+1(ActualRegisterLane.ActualRegisterLane.lane_store after).
   { exists(prefix++[::sample]),(remaining++future),next,(ActualFlatEdgeView.ActualFlatEdgeView.view_state after). exact(conj NewWhole(conj NewLength(conj NewRun(conj(ActualFlatEdgeView.ActualFlatEdgeView.view_root after)erefl)))). }
   have History:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
   have NewHistory:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history_next q choices initial whole k older edge_inputs states sample next tokens stores entry labels cache query output view after History Evaluate Reached.
   have NewPrefix:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole next.
   { destruct prefix as[|first rest];first discriminate Length.
     exists first,(rest++[::sample]),(remaining++future). split;first exact NewWhole. exact NewRun. }
   have NewExecution:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_next q choices initial whole k older edge_inputs states sample next tokens stores entry labels cache query output view after Execution NewPrefix NewHistory.
   have[last[past[last_inputs[ts[ss[en[ls[ca[qu[ou[last_view[Result[LastEvaluate Last]]]]]]]]]]]]]:=IH(prefix++[::sample])k.+1 states sample next _ _ _ _ _ _ _ final after NewWhole NewLength NewRun NewExecution Evaluate Tail.
   exists last,past,last_inputs,ts,ss,en,ls,ca,qu,ou,last_view. split;first exact Result. split;first exact LastEvaluate.
   rewrite seq.size_cat /= addn1 addSn -addnS in Last. exact Last.
Qed.
Theorem execute_nonempty_edge q choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists past last_inputs tokens stores entry labels cache query output,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(size samples))past last_inputs final,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)past last_inputs final view tokens stores entry labels cache query output /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(size samples))1[::lo_module_0]0%num[::]past last_inputs false=Some final.
Proof.
 move=> Whole Initialize Along Run.
 have[states[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have[view _]:=ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun:LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num[::sample]initial=Some states.
 { cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
 have FirstReached:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)0(ActualRegisterLane.ActualRegisterLane.lane_store view).
 { exists[::sample],(samples++future),states,(ActualFlatEdgeView.ActualFlatEdgeView.view_state view). split;first by rewrite Whole. split;first reflexivity. exact(conj FirstRun(conj(ActualFlatEdgeView.ActualFlatEdgeView.view_root view)erefl)). }
 have FirstHistory:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history_first q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))0 sample states view Initialize Evaluate FirstReached.
 have FirstPrefix:EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
 { exists sample,[::],(samples++future). split;first by rewrite Whole. exact FirstRun. }
 have First:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_first q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))sample states view Initialize FirstPrefix FirstHistory.
 have[last[past[last_inputs[tokens[stores[entry[labels[cache[query[output[last_view[Execution[LastEvaluate Last]]]]]]]]]]]]]:=execute_tail_edge q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)future samples[::sample]0 initial sample states _ (fun _=>None)None[::]None None None final view Whole erefl FirstRun First Evaluate Tail.
 cbn[seq.size]in Last. rewrite add1n in Last. inversion Last;subst last.
 exists past,last_inputs,tokens,stores,entry,labels,cache,query,output,last_view.
 exact(conj Execution LastEvaluate).
Qed.
Theorem supported_prefix_edge q choices inputs initial sample samples future final :
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 MemoryProofSupportLayers.MemoryProofSupportLayers.memory_no_trap_run choices inputs initial ->
 MemorySuccessfulReferenceSafetyV2.MemorySuccessfulReferenceSafetyV2.successful_reference_run choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists past last_inputs tokens stores entry labels cache query output,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(size samples))past last_inputs final,
 exists items,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)past last_inputs final view tokens stores entry labels cache query output /\
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(size samples))1[::lo_module_0]0%num[::]past last_inputs false=Some final /\
 MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)past last_inputs final view tokens stores entry labels cache query output items /\
 size labels<=1 /\
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_full q(ActualRegisterLane.ActualRegisterLane.lane_store view)=false) /\
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->
 is_zero(Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(ActualRegisterLane.ActualRegisterLane.lane_store view))=false) /\
 (Store.acc 45243%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2 ->
 MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=true ->
 Store.acc(MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::true] ->labels=[::entry]).
Proof.
 move=> Whole Initialize Along Support Safety Run.
 have[past[last_inputs[tokens[stores[entry[labels[cache[query[output[view[Execution Evaluate]]]]]]]]]]]:=execute_nonempty_edge q choices inputs initial sample samples future final Whole Initialize Along Run.
 have[items Events]:=MemoryQueueExecutionEvents.MemoryQueueExecutionEvents.execution_has_events _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 exists past,last_inputs,tokens,stores,entry,labels,cache,query,output,view,items.
 split;first exact Execution. split;first exact Evaluate. split;first exact Events. split.
 - exact(EXMemoryReferenceSupportedCapacityV2.EXMemoryReferenceSupportedCapacityV2.supported_bound q choices inputs initial(size samples)past last_inputs final view tokens stores entry labels cache query output Initialize Along Support items Safety Events).
 - split.
   + exact(EXMemoryReferenceSupportedCapacityV2.EXMemoryReferenceSupportedCapacityV2.supported_not_full q choices inputs initial(size samples)past last_inputs final view tokens stores entry labels cache query output Initialize Along Support items Safety Events).
   + split.
     * exact(EXMemoryReferenceSupportedCapacityV2.EXMemoryReferenceSupportedCapacityV2.supported_input_accepted q choices inputs initial(size samples)past last_inputs final view tokens stores entry labels cache query output Initialize Along Support items Safety Events).
     * exact(EXMemoryReferenceSupportedCapacityV2.EXMemoryReferenceSupportedCapacityV2.supported_input_singleton q choices inputs initial(size samples)past last_inputs final view tokens stores entry labels cache query output Initialize Along Support items Safety Events).
Qed.
Print Assumptions execute_nonempty_edge.
Print Assumptions supported_prefix_edge.
End EXMemoryReferenceSupportedEdgeRun.
