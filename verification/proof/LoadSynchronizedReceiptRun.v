From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptExecution LoExecuteSamplesInversion.
Module LoadSynchronizedReceiptRun.














Local Opaque lo_module_0_stmts firrtl.LoFormalCircuit.LoFormalCircuit.eval_module.

Lemma execute_tail choices initial whole future remaining:
 forall prefix (current:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices) records final,
 whole=prefix++remaining++future ->size prefix=(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1 ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current) ->
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current).+1[::lo_module_0]0%num remaining(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current)=Some final ->
 exists last last_records,
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole last last_records /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices last=final /\
 (NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices last).+1=size prefix+size remaining.
Proof.
 induction remaining as[|sample remaining IH];intros prefix current records final Whole Length PrefixRun Execution Run.
 - cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]in Run. inversion Run;subst final.
   exists current,records. split;first exact Execution. split;first reflexivity. by rewrite addn0 Length.
 - destruct current as[k older edge_inputs states view tokens stores entry labels cache query output].
   cbn[NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states]in Length,PrefixRun,Run|-*.
   have[next_state[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[after _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining++future by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(prefix++[::sample])initial=Some next_state.
   { rewrite firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples_append PrefixRun add0n Length. cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
   have Reached:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k.+1(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
   { exists(prefix++[::sample]),(remaining++future),next_state,(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after).
     exact(conj NewWhole(conj NewLength(conj NewRun(conj(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after)erefl)))). }
   have OldExecution:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial whole
    (@NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.Point choices k older edge_inputs states view tokens stores entry labels cache query output)records Execution.
   have History:=NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole k older edge_inputs states view tokens stores entry labels cache query output OldExecution.
   have NewHistory:=NutProof.EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history_next NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole k older edge_inputs states sample next_state tokens stores entry labels cache query output view after History Evaluate Reached.
   have NewPrefix:NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial whole next_state.
   { destruct prefix as[|first rest];first discriminate Length.
     exists first,(rest++[::sample]),(remaining++future). split;first exact NewWhole. exact NewRun. }
   have Link:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole k older edge_inputs states sample next_state
    tokens stores entry labels cache query output view after OldExecution NewPrefix NewHistory.
   pose nextpoint:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of after
    (NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens)
    (EXFunctionHistory.EXFunctionHistory.record_issue k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)stores)
    (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)
    (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels
     (NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)labels)
    (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens cache)
    (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)tokens query)
    (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)query output).
   pose nextrecords:=NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.advance(NutProof.MemoryQueueHistory.MemoryQueueHistory.event_of NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))
    (NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens entry)(NutProof.LoadDataQueueContents.LoadDataQueueContents.payload(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))records.
   have NewExecution:NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole nextpoint nextrecords.
   { exact(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.next choices initial whole _ nextpoint records Execution Link Evaluate). }
   have[last[last_records[Result[LastState Last]]]]:=IH(prefix++[::sample])nextpoint nextrecords final NewWhole NewLength NewRun NewExecution Tail.
   exists last,last_records. split;first exact Result. split;first exact LastState.
   rewrite seq.size_cat /= addn1 addSn -addnS in Last. exact Last.
Qed.

(* The sole input is the real original execution prefix and its initializer.
   The data records, EF history and all numbered receipt births are outputs. *)
Theorem execute_prefix choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists current records,
 NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records /\
 NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current=final /\NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current=size samples /\
 NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.history choices(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)final(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)records /\
 NutProof.LoadDataReceiptHistory.LoadDataReceiptHistory.erase records=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current /\
 List.Forall(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.birth choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current)records.
Proof.
 move=>Whole Initialize Run.
 have[states[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have[view _]:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun:firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices 0[::lo_module_0]0%num[::sample]initial=Some states.
 { cbn[firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples]. rewrite Evaluate. reflexivity. }
 have Reached:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)0(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
 { exists[::sample],(samples++future),states,(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view).
   split;first by rewrite Whole. split;first reflexivity. exact(conj FirstRun(conj(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)erefl)). }
 have FirstTrace:=NutProof.EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history_first NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))0 sample states view Initialize Evaluate Reached.
 have FirstPrefix:NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
 { exists sample,[::],(samples++future). split;first by rewrite Whole. exact FirstRun. }
 have First:=NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.first choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))sample states view Initialize Evaluate FirstPrefix FirstTrace.
 pose firstpoint:=NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None.
 have[current[records[History[State Last]]]]:=execute_tail choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)future samples[::sample]firstpoint [::] final Whole erefl FirstRun First Tail.
 have Cycle:NutProof.EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current=size samples.
 { cbn[seq.size]in Last. rewrite add1n in Last. by injection Last. }
 exists current,records. split;first exact History. split;first exact State. split;first exact Cycle.
 split.
 - rewrite -State. exact(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.data_history choices initial _ current records History).
 - split;[exact(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.erased_labels choices initial _ current records History)|exact(NutProof.LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.numbered_births choices initial _ current records History)].
Qed.
Print Assumptions execute_prefix.
End LoadSynchronizedReceiptRun.
