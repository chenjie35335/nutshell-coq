From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptExecution LoExecuteSamplesInversion.
Module LoadSynchronizedReceiptRun.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module Trace:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module T:=EXWBCheckerTokenStep.EXWBCheckerTokenStep.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module H:=LoadDataReceiptHistory.LoadDataReceiptHistory.
Module D:=LoadDataQueueContents.LoadDataQueueContents.
Module E:=MemoryQueueHistory.MemoryQueueHistory.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts R.eval_module.

Lemma execute_tail choices initial whole future remaining:
 forall prefix (current:P.point choices) records final,
 whole=prefix++remaining++future ->size prefix=(P.cycle choices current).+1 ->
 R.execute_samples choices 0[::lo_module_0]0%num prefix initial=Some(P.states choices current) ->
 S.execution choices initial whole current records ->
 R.execute_samples choices(P.cycle choices current).+1[::lo_module_0]0%num remaining(P.states choices current)=Some final ->
 exists last last_records,
 S.execution choices initial whole last last_records /\P.states choices last=final /\
 (P.cycle choices last).+1=size prefix+size remaining.
Proof.
 induction remaining as[|sample remaining IH];intros prefix current records final Whole Length PrefixRun Execution Run.
 - cbn[R.execute_samples]in Run. inversion Run;subst final.
   exists current,records. split;first exact Execution. split;first reflexivity. by rewrite addn0 Length.
 - destruct current as[k older edge_inputs states view tokens stores entry labels cache query output].
   cbn[P.cycle P.states]in Length,PrefixRun,Run|-*.
   have[next_state[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
   have[after _]:=V.successful_edge_view _ _ _ _ _ Evaluate.
   have NewWhole:whole=(prefix++[::sample])++remaining++future by rewrite -catA.
   have NewLength:size(prefix++[::sample])=k.+2 by rewrite seq.size_cat /= addn1 Length.
   have NewRun:R.execute_samples choices 0[::lo_module_0]0%num(prefix++[::sample])initial=Some next_state.
   { rewrite R.execute_samples_append PrefixRun add0n Length. cbn[R.execute_samples]. rewrite Evaluate. reflexivity. }
   have Reached:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k.+1(A.lane_store after).
   { exists(prefix++[::sample]),(remaining++future),next_state,(V.view_state after).
     exact(conj NewWhole(conj NewLength(conj NewRun(conj(V.view_root after)erefl)))). }
   have OldExecution:=S.actual_execution choices initial whole
    (@P.Point choices k older edge_inputs states view tokens stores entry labels cache query output)records Execution.
   have History:=EF.projects_trace Q.LoadQueue choices initial whole k older edge_inputs states view tokens stores entry labels cache query output OldExecution.
   have NewHistory:=Trace.history_next Q.LoadQueue choices initial whole k older edge_inputs states sample next_state tokens stores entry labels cache query output view after History Evaluate Reached.
   have NewPrefix:EF.prefix_execution choices initial whole next_state.
   { destruct prefix as[|first rest];first discriminate Length.
     exists first,(rest++[::sample]),(remaining++future). split;first exact NewWhole. exact NewRun. }
   have Link:=P.link_next Q.LoadQueue choices initial whole k older edge_inputs states sample next_state
    tokens stores entry labels cache query output view after OldExecution NewPrefix NewHistory.
   pose nextpoint:=P.point_of after
    (T.advance_tokens k(A.lane_store view)tokens)
    (EXFunctionHistory.EXFunctionHistory.record_issue k(A.lane_store view)stores)
    (J.advance k(A.lane_store view)tokens entry)
    (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels
     (E.event_of Q.LoadQueue(V.view_state after))(J.advance k(A.lane_store view)tokens entry)labels)
    (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(V.view_state view)tokens cache)
    (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(V.view_state view)tokens query)
    (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(V.view_state view)query output).
   pose nextrecords:=H.advance(E.event_of Q.LoadQueue(V.view_state after))
    (J.advance k(A.lane_store view)tokens entry)(D.payload(V.view_state after))records.
   have NewExecution:S.execution choices initial whole nextpoint nextrecords.
   { exact(S.next choices initial whole _ nextpoint records Execution Link Evaluate). }
   have[last[last_records[Result[LastState Last]]]]:=IH(prefix++[::sample])nextpoint nextrecords final NewWhole NewLength NewRun NewExecution Tail.
   exists last,last_records. split;first exact Result. split;first exact LastState.
   rewrite seq.size_cat /= addn1 addSn -addnS in Last. exact Last.
Qed.

(* The sole input is the real original execution prefix and its initializer.
   The data records, EF history and all numbered receipt births are outputs. *)
Theorem execute_prefix choices inputs initial sample samples future final:
 LoRunPrefixSamples.LoRunPrefixSamples.samples inputs=(sample::samples)++future ->
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 R.execute_samples choices 0[::lo_module_0]0%num(sample::samples)initial=Some final ->
 exists current records,
 S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records /\
 P.states choices current=final /\P.cycle choices current=size samples /\
 H.history choices(P.cycle choices current)final(P.tokens choices current)(P.stores choices current)(P.entry choices current)records /\
 H.erase records=P.labels choices current /\
 List.Forall(S.birth choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current)records.
Proof.
 move=>Whole Initialize Run.
 have[states[Evaluate Tail]]:=LoExecuteSamplesInversion.LoExecuteSamplesInversion.execute_samples_cons_inv _ _ _ _ _ _ _ _ Run.
 have[view _]:=V.successful_edge_view _ _ _ _ _ Evaluate.
 have FirstRun:R.execute_samples choices 0[::lo_module_0]0%num[::sample]initial=Some states.
 { cbn[R.execute_samples]. rewrite Evaluate. reflexivity. }
 have Reached:DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)0(A.lane_store view).
 { exists[::sample],(samples++future),states,(V.view_state view).
   split;first by rewrite Whole. split;first reflexivity. exact(conj FirstRun(conj(V.view_root view)erefl)). }
 have FirstTrace:=Trace.history_first Q.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))0 sample states view Initialize Evaluate Reached.
 have FirstPrefix:EF.prefix_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)states.
 { exists sample,[::],(samples++future). split;first by rewrite Whole. exact FirstRun. }
 have First:=S.first choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)
  (head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))sample states view Initialize Evaluate FirstPrefix FirstTrace.
 pose firstpoint:=P.point_of view EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]None None None.
 have[current[records[History[State Last]]]]:=execute_tail choices initial
  (LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)future samples[::sample]firstpoint [::] final Whole erefl FirstRun First Tail.
 have Cycle:P.cycle choices current=size samples.
 { cbn[seq.size]in Last. rewrite add1n in Last. by injection Last. }
 exists current,records. split;first exact History. split;first exact State. split;first exact Cycle.
 split.
 - rewrite -State. exact(S.data_history choices initial _ current records History).
 - split;[exact(S.erased_labels choices initial _ current records History)|exact(S.numbered_births choices initial _ current records History)].
Qed.
Print Assumptions execute_prefix.
End LoadSynchronizedReceiptRun.
