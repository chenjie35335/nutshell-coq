From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptExecution.
Module LoadSynchronizedQueueProjection.















(* Only proof-side queue labels change. The actual edge, original prefix,
   issue ledger and cache/request owners are definitionally the same. *)
Definition relabel choices (point:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices) labels :=
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices point)
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices point)labels(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices point)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices point).

Lemma actual_unchanged choices point labels:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices(relabel choices point labels) = EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices point.
Proof. reflexivity. Qed.

Lemma advance_link q choices initial whole before after oldlabels:
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::]
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole(relabel choices before oldlabels) ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole(relabel choices before oldlabels)
  (relabel choices after(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)oldlabels)).
Proof.
 move=> Link. destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Old Prefix Next].
 cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry relabel]. move=> Eval Execution.
 have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Next(ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
 have Previous:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have NextQ:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history_next q choices initial whole k older i0 s0 i1 s1 tok origin captured oldlabels credit pending buffered v0 v1 Previous Eval Reached.
 exact(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link_next q choices initial whole k older i0 s0 i1 s1 tok origin captured oldlabels credit pending buffered v0 v1 Execution Prefix NextQ).
Qed.

Theorem execution_projection q choices initial whole current records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 exists labels,EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.actual_execution q choices initial whole(relabel choices current labels).
Proof.
 move=> History. induction History as[reset_inputs inputs states view Init Eval Prefix First|before after records Past IH Link Eval].
 - exists[::].
   have Reached:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ First(ActualFlatEdgeView.ActualFlatEdgeView.view_state view)(ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have FirstQ:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.history_first q choices initial whole reset_inputs 0 inputs states view Init Eval Reached.
   exact(EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.execution_first q choices initial whole reset_inputs inputs states view Init Prefix FirstQ).
 - destruct IH as[oldlabels Execution].
   exists(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)oldlabels).
   exact(EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.link_right_execution q choices initial whole _ _
    (advance_link q choices initial whole before after oldlabels Link Eval Execution)).
Qed.

(* Replay of the actual incoming edge, with the old labels recovered from
   the same synchronized prefix; no independent-history state equality. *)
Theorem incoming_projection q choices initial whole before after records:
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole before records ->
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial whole before after ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices after))1[::lo_module_0]0%num[::]
  (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices before)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.inputs choices after)false=Some(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices after) ->
 exists oldlabels,
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link q choices initial whole(relabel choices before oldlabels)
  (relabel choices after(EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices after)))
   (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices after)oldlabels)).
Proof.
 move=> History Link Eval. have[labels Execution]:=execution_projection q choices initial whole before records History.
 exists labels. exact(advance_link q choices initial whole before after labels Link Eval Execution).
Qed.
Print Assumptions execution_projection.
Print Assumptions incoming_projection.
End LoadSynchronizedQueueProjection.
