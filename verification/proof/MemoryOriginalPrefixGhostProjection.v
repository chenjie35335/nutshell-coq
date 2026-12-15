From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require MemoryOriginalPrefixStoreUnique EXMemoryPendingFlowExecution EXMemoryRequestPipelineTrace EXMemoryReportJointHistory EXMemoryReportQueueHistory MemoryQueueHistory MemoryQueueContentsEdge.
Module MemoryOriginalPrefixGhostProjection.













Definition event_store q(store:Store.t):=NutProof.MemoryQueueHistory.MemoryQueueHistory.Event
 (is_zero(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q)store))(lsb(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)store))
 (lsb(Store.acc(NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire_wire q)store))(MemoryQueueContentsEdge.MemoryQueueContentsEdge.incoming q store).
Inductive history(q:NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.queue)(choices:firrtl.LoFormalExpr.LoFormalExpr.invalid_choices)(initial:firrtl.LoCircuit.LoCircuit.circuit_state)(whole:seq(seq(VarOrder.T*bits))):
 nat->Store.t->NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens->(nat->option Store.t)->option NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture->seq(option NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture)->Prop:=
| projected_first:forall source,NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole 0 source ->
 history q choices initial whole 0 source EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens(fun _=>None)None[::]
| projected_next:forall k before_values after_values tokens stores entry labels,
 history q choices initial whole k before_values tokens stores entry labels ->
 NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k.+1 after_values ->
 history q choices initial whole k.+1 after_values(NutProof.EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k before_values tokens)(NutProof.EXFunctionHistory.EXFunctionHistory.record_issue k before_values stores)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k before_values tokens entry)
 (NutProof.EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(event_store q after_values)(NutProof.EXMemoryReportJointHistory.EXMemoryReportJointHistory.advance k before_values tokens entry)labels).
Lemma trace_reached q choices initial whole k states tokens stores entry labels cache query output phase previous inputs
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 NutProof.EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history q choices initial whole k states tokens stores entry labels cache query output ->NutProof.DUTMemoryReportWidthOwnerExecution.DUTMemoryReportWidthOwnerExecution.reached choices initial whole k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof. move=>Actual. exact(NutProof.EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached q choices initial whole k states tokens stores entry labels cache query output Actual(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)). Qed.
Theorem project q choices initial whole k previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices(firrtl.LoFormalExpr.LoFormalExpr.Cycle k)previous inputs states)tokens stores entry labels cache query output:
 NutProof.EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution q choices initial whole k previous inputs states view tokens stores entry labels cache query output ->history q choices initial whole k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)tokens stores entry labels.
Proof.
 move=>Execution.
 induction Execution as[reset_inputs inputs0 states view Init Prefix Trace0|k older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Past IH Prefix Trace1].
 - apply projected_first. exact(trace_reached q choices initial whole 0 states _ _ _ _ _ _ _ _ _ _ view Trace0).
 - exact(projected_next q choices initial whole k(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)tokens stores entry labels IH(trace_reached q choices initial whole k.+1 s1 _ _ _ _ _ _ _ _ _ _ v1 Trace1)).
Qed.
Theorem unique q choices initial whole k left_values left_tokens left_stores left_entry left_labels:
 history q choices initial whole k left_values left_tokens left_stores left_entry left_labels ->
 forall right_values right_tokens right_stores right_entry right_labels,
 history q choices initial whole k right_values right_tokens right_stores right_entry right_labels ->
 left_values=right_values /\left_tokens=right_tokens /\left_stores=right_stores /\left_entry=right_entry /\left_labels=right_labels.
Proof.
 move=>Left. induction Left as[source Reach|k before_values after_values tokens stores entry labels Past IH Reach];move=>right_values right_tokens right_stores right_entry right_labels Other.
 - inversion Other as[source2 Reach2|];subst.
   split;first exact(MemoryOriginalPrefixStoreUnique.MemoryOriginalPrefixStoreUnique.reached_store choices initial whole 0 _ _ Reach Reach2).
   repeat split;reflexivity.
 - inversion Other as[|k2 before2 after2 tokens2 stores2 entry2 labels2 Past2 Reach2];subst.
   have[Values[Tokens[Stores[Entry LabelsEq]]]]:=IH before2 tokens2 stores2 entry2 labels2 Past2.
   have Current:=MemoryOriginalPrefixStoreUnique.MemoryOriginalPrefixStoreUnique.reached_store choices initial whole k.+1 _ _ Reach Reach2.
   split;first exact Current.
   rewrite Values Tokens Stores Entry LabelsEq Current. repeat split;reflexivity.
Qed.
Print Assumptions unique.
End MemoryOriginalPrefixGhostProjection.
