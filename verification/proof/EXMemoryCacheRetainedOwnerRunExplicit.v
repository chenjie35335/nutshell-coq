From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowRun EXMemoryCacheRetainedOwnerExplicit.
Module EXMemoryCacheRetainedOwnerRunExplicit.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem execute_prefix_cache_owner q choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists past last_inputs tokens stores entry labels cache query output,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(size samples))past last_inputs final,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)past last_inputs final view tokens stores entry labels cache query output /\
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)final tokens stores entry labels cache query output /\
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output /\
 EXMemoryCacheRetainedOwnerOrigin.EXMemoryCacheRetainedOwnerOrigin.retained q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)stores entry cache.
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
 have[last[past[last_inputs[tokens[stores[entry[labels[cache[query[output[last_view[Execution Last]]]]]]]]]]]]:=EXMemoryPendingFlowRun.EXMemoryPendingFlowRun.execute_tail q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)future samples[::sample]0 initial sample states _ (fun _=>None)None[::]None None None final view Whole erefl FirstRun First Tail.
 cbn[seq.size]in Last. rewrite add1n in Last. inversion Last;subst last.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial(size samples)past last_inputs final last_view tokens stores entry labels cache query output Initialize Along Execution.
 have Owner:=EXMemoryCacheRetainedOwnerExplicit.EXMemoryCacheRetainedOwnerExplicit.cache_cpu_has_retained_owner q choices inputs initial(size samples)past last_inputs final last_view tokens stores entry labels cache query output Initialize Along Execution.
 exists past,last_inputs,tokens,stores,entry,labels,cache,query,output,last_view.
 split;first exact Execution.
 split;first exact(EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution).
 exact(conj Flow Owner).
Qed.
Print Assumptions execute_prefix_cache_owner.
End EXMemoryCacheRetainedOwnerRunExplicit.
