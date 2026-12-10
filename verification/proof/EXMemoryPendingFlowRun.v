From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryPendingFlowExecution LoExecuteSamplesInversion.
Module EXMemoryPendingFlowRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma execute_tail q choices initial whole future remaining:forall prefix k older edge_inputs states tokens stores entry labels cache query output final
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older edge_inputs states),
 whole=prefix++remaining++future ->size prefix=k.+1 ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some states ->
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k older edge_inputs states view tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k.+1[::lo_module_0]0%num remaining states=Some final ->
 exists last past last_inputs tokens stores entry labels cache query output,
 exists last_view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle last)past last_inputs final,
 EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole last past last_inputs final last_view tokens stores entry labels cache query output /\ last.+1=size prefix+size remaining.
Proof.
 induction remaining as[|sample remaining IH];intros prefix k older edge_inputs states tokens stores entry labels cache query output final view Whole Length PrefixRun Execution Run.
 - cbn[LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final.
   exists k,older,edge_inputs,tokens,stores,entry,labels,cache,query,output,view. split;first exact Execution. by rewrite addn0 Length.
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
   have[last[past[last_inputs[ts[ss[en[ls[ca[qu[ou[last_view[Result Last]]]]]]]]]]]]:=IH(prefix++[::sample])k.+1 states sample next _ _ _ _ _ _ _ final after NewWhole NewLength NewRun NewExecution Tail.
   exists last,past,last_inputs,ts,ss,en,ls,ca,qu,ou,last_view. split;first exact Result.
   rewrite seq.size_cat /= addn1 addSn -addnS in Last. exact Last.
Qed.
Theorem execute_prefix_flow q choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists past last_inputs tokens stores entry labels cache query output,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(size samples))past last_inputs final,
 EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)(size samples)final tokens stores entry labels cache query output /\
 EXMemoryPendingFlowInvariant.EXMemoryPendingFlowInvariant.flow(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens entry cache query output.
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
 have[last[past[last_inputs[tokens[stores[entry[labels[cache[query[output[last_view[Execution Last]]]]]]]]]]]]:=execute_tail q choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)future samples[::sample]0 initial sample states _ (fun _=>None)None[::]None None None final view Whole erefl FirstRun First Tail.
 cbn[seq.size]in Last. rewrite add1n in Last. inversion Last;subst last.
 have[Flow Window]:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_preserves_flow q choices inputs initial(size samples)past last_inputs final last_view tokens stores entry labels cache query output Initialize Along Execution.
 exists past,last_inputs,tokens,stores,entry,labels,cache,query,output,last_view.
 split;last exact Flow. exact(EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution).
Qed.
Print Assumptions execute_prefix_flow.
End EXMemoryPendingFlowRun.
