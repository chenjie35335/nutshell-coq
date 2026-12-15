From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require EXMemoryRequestPipelineExecution DUTQueuePacketOriginWitness LoRunPrefixSamples.
Module EXMemoryRequestPipelineTrace.
Inductive history(q:MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:LoFormalExpr.LoFormalExpr.invalid_choices)(initial:LoCircuit.LoCircuit.circuit_state)(whole:seq(seq(VarOrder.T*bits))):
 nat->LoCircuit.LoCircuit.circuit_state->EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->
 option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->seq(option EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)->
 option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->
 option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->option EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture->Prop :=
| history_first :forall initial_inputs k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] 0%num [::] [::]initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k)1 [::lo_module_0] 0%num [::]initial inputs false=Some states ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k(ActualRegisterLane.ActualRegisterLane.lane_store view) ->
 history q choices initial whole k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None [::]None None None
| history_next :forall k older i0 s0 i1 s1 tokens stores entry labels cache query output
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k)older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)s0 i1 s1),
 history q choices initial whole k s0 tokens stores entry labels cache query output ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle k.+1)1 [::lo_module_0] 0%num [::]s0 i1 false=Some s1 ->
 DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k.+1(ActualRegisterLane.ActualRegisterLane.lane_store v1) ->
 history q choices initial whole k.+1 s1(EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k(ActualRegisterLane.ActualRegisterLane.lane_store v0)stores)
 (EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)
 (EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))(EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k(ActualRegisterLane.ActualRegisterLane.lane_store v0)tokens entry)labels)
 (EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens cache)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_query k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query)
 (EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.advance_output(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)query output).

Theorem projects_pipeline q choices initial whole k states tokens stores entry labels cache query output :
 history q choices initial whole k states tokens stores entry labels cache query output ->EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history q choices k states tokens stores entry labels cache query output.
Proof.
 move=> History. induction History as
 [initial_inputs k inputs states view Initialize Evaluate Reached
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate Reached].
 - exact(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history_first q choices initial_inputs initial k inputs states view Initialize Evaluate).
 - exact(EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.history_next q choices k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 IH Evaluate).
Qed.
Theorem current_reached q choices initial whole k states tokens stores entry labels cache query output :
 history q choices initial whole k states tokens stores entry labels cache query output ->
 forall state,LoCircuit.LoCircuit.state_at [::]states=Some state ->DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k(LoCircuit.LoCircuit.current_values state).
Proof.
 move=> History. induction History as
 [initial_inputs k inputs states view Initialize Evaluate Reached
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate Reached];move=> state Root.
 - have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root view. rewrite Root in Actual. inversion Actual;subst state. exact Reached.
 - have Actual:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v1. rewrite Root in Actual. inversion Actual;subst state. exact Reached.
Qed.
Theorem credits_reached q choices initial whole k states tokens stores entry labels cache query output :
 history q choices initial whole k states tokens stores entry labels cache query output ->EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.credits_reached choices initial whole query output.
Proof.
 move=> History. induction History as
 [initial_inputs k inputs states view Initialize Evaluate Reached
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate Reached].
 - move=> e[Impossible|Impossible];discriminate Impossible.
 - have Current:=current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ History(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0).
   exact(EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.advance_reached choices initial whole k(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)tokens query output IH Current).
Qed.
Theorem extend_history q choices initial whole k states tokens stores entry labels cache query output :
 history q choices initial whole k states tokens stores entry labels cache query output ->forall future,
 history q choices initial(whole++future)k states tokens stores entry labels cache query output.
Proof.
 move=> History. induction History as
 [initial_inputs k inputs states view Initialize Evaluate Reached
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate Reached];move=> future.
 - exact(history_first q choices initial(whole++future)initial_inputs k inputs states view Initialize Evaluate(EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.reached_extend _ _ _ _ _ _ Reached)).
 - exact(history_next q choices initial(whole++future)k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1(IH future)Evaluate(EXMemoryRequestPipelineExecution.EXMemoryRequestPipelineExecution.reached_extend _ _ _ _ _ _ Reached)).
Qed.
Definition cache_witnessed q choices initial whole current_stores(e:EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture):Prop :=
 exists older inputs states tokens stores entry labels cache query output,
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e))older inputs states,
 history q choices initial whole(EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e)states tokens stores entry labels cache query output /\
 EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_store e=ActualRegisterLane.ActualRegisterLane.lane_store view /\EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_ex_token e=EXWBCheckerTokenStep.EXWBCheckerTokenStep.ex_token tokens /\
 is_zero(Store.acc 3436%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true /\
 is_zero(Store.acc 3436%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false /\
 (forall id,id<EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_cycle e ->current_stores id=stores id).
Theorem same_cache_witness q choices initial whole k states tokens stores entry labels cache query output :
 history q choices initial whole k states tokens stores entry labels cache query output ->forall e,cache=Some e ->cache_witnessed q choices initial whole stores e.
Proof.
 move=> History. induction History as
 [initial_inputs k inputs states view Initialize Evaluate Reached
 |k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 History IH Evaluate Reached];move=> e At.
 - discriminate At.
 - have[Old|[Idle[Busy New]]]:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.advance_cases _ _ _ _ _ At.
   + have Pipe:=projects_pipeline _ _ _ _ _ _ _ _ _ _ _ _ _ History.
     have Cache:=EXMemoryRequestPipelineHistory.EXMemoryRequestPipelineHistory.projects_same_cache _ _ _ _ _ _ _ _ _ _ _ Pipe.
     have Age:=EXMemoryCacheCreditHistory.EXMemoryCacheCreditHistory.capture_earlier _ _ _ _ _ _ _ _ _ Cache e Old.
     destruct(IH e Old)as[past[inputs[pstates[ptokens[pstores[pentry[plabels[pcache[pquery[poutput[pview[Previous[Source[Token[WasIdle[WasBusy Maps]]]]]]]]]]]]]]]].
     exists past,inputs,pstates,ptokens,pstores,pentry,plabels,pcache,pquery,poutput,pview.
     split;first exact Previous. split;first exact Source. split;first exact Token. split;first exact WasIdle. split;first exact WasBusy.
     move=> id Bound. rewrite(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older k _ stores id(ltn_trans Bound Age)). exact(Maps id Bound).
   + subst e. exists older,i0,s0,tokens,stores,entry,labels,cache,query,output,v0.
     split;first exact History. split;first reflexivity. split;first reflexivity. split;first exact Idle. split;first exact Busy.
     move=> id Bound. exact(EXMemoryReportJointWitness.EXMemoryReportJointWitness.record_issue_preserves_older _ _ _ _ Bound).
Qed.
Print Assumptions projects_pipeline.
Print Assumptions same_cache_witness.
End EXMemoryRequestPipelineTrace.
