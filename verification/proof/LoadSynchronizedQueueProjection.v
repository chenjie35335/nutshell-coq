From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require LoadSynchronizedReceiptExecution.
Module LoadSynchronizedQueueProjection.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module PF:=EXMemoryReportExecutionAncestorFacts.EXMemoryReportExecutionAncestorFacts.
Module EF:=EXMemoryPendingFlowExecution.EXMemoryPendingFlowExecution.
Module Trace:=EXMemoryRequestPipelineTrace.EXMemoryRequestPipelineTrace.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module E:=MemoryQueueHistory.MemoryQueueHistory.
Module J:=EXMemoryReportJointHistory.EXMemoryReportJointHistory.
Module L:=EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.

(* Only proof-side queue labels change. The actual edge, original prefix,
   issue ledger and cache/request owners are definitionally the same. *)
Definition relabel choices (point:P.point choices) labels :=
 P.point_of(P.actual choices point)(P.tokens choices point)(P.stores choices point)
  (P.entry choices point)labels(P.cache choices point)(P.query choices point)(P.output choices point).

Lemma actual_unchanged choices point labels:
 P.actual choices(relabel choices point labels) = P.actual choices point.
Proof. reflexivity. Qed.

Lemma advance_link q choices initial whole before after oldlabels:
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::]
  (P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 PF.actual_execution q choices initial whole(relabel choices before oldlabels) ->
 P.link q choices initial whole(relabel choices before oldlabels)
  (relabel choices after(L.advance_labels(E.event_of q(V.view_state(P.actual choices after)))
   (P.entry choices after)oldlabels)).
Proof.
 move=> Link. destruct Link as[k older i0 s0 i1 s1 tok origin captured queued credit pending buffered v0 v1 Old Prefix Next].
 cbn[P.point_of P.cycle P.states P.inputs P.actual P.entry relabel]. move=> Eval Execution.
 have Reached:=Trace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ Next(V.view_state v1)(V.view_root v1).
 have Previous:=EF.projects_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Execution.
 have NextQ:=Trace.history_next q choices initial whole k older i0 s0 i1 s1 tok origin captured oldlabels credit pending buffered v0 v1 Previous Eval Reached.
 exact(P.link_next q choices initial whole k older i0 s0 i1 s1 tok origin captured oldlabels credit pending buffered v0 v1 Execution Prefix NextQ).
Qed.

Theorem execution_projection q choices initial whole current records:
 S.execution choices initial whole current records ->
 exists labels,PF.actual_execution q choices initial whole(relabel choices current labels).
Proof.
 move=> History. induction History as[reset_inputs inputs states view Init Eval Prefix First|before after records Past IH Link Eval].
 - exists[::].
   have Reached:=Trace.current_reached _ _ _ _ _ _ _ _ _ _ _ _ _ First(V.view_state view)(V.view_root view).
   have FirstQ:=Trace.history_first q choices initial whole reset_inputs 0 inputs states view Init Eval Reached.
   exact(EF.execution_first q choices initial whole reset_inputs inputs states view Init Prefix FirstQ).
 - destruct IH as[oldlabels Execution].
   exists(L.advance_labels(E.event_of q(V.view_state(P.actual choices after)))(P.entry choices after)oldlabels).
   exact(PF.link_right_execution q choices initial whole _ _
    (advance_link q choices initial whole before after oldlabels Link Eval Execution)).
Qed.

(* Replay of the actual incoming edge, with the old labels recovered from
   the same synchronized prefix; no independent-history state equality. *)
Theorem incoming_projection q choices initial whole before after records:
 S.execution choices initial whole before records ->
 P.link Q.LoadQueue choices initial whole before after ->
 R.eval_module choices(F.Cycle(P.cycle choices after))1[::lo_module_0]0%num[::]
  (P.states choices before)(P.inputs choices after)false=Some(P.states choices after) ->
 exists oldlabels,
 P.link q choices initial whole(relabel choices before oldlabels)
  (relabel choices after(L.advance_labels(E.event_of q(V.view_state(P.actual choices after)))
   (P.entry choices after)oldlabels)).
Proof.
 move=> History Link Eval. have[labels Execution]:=execution_projection q choices initial whole before records History.
 exists labels. exact(advance_link q choices initial whole before after labels Link Eval Execution).
Qed.
Print Assumptions execution_projection.
Print Assumptions incoming_projection.
End LoadSynchronizedQueueProjection.
