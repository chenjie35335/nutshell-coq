From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require MemoryQueueReferenceCountStep.
Module MemoryQueueReferenceHold.
Section Step.
Context {choices pp pn older i0 s0 i1 s1}
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pp older i0 s0)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices pn s0 i1 s1).
Theorem quiet_unobserved_preserves q entry labels:
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)=false ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=false ->
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))entry labels=
 if MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))then labels else[::].
Proof.
 move=> Unobserved Quiet.
 have[e[d[f[iv[Ve[Vd[Vf[Vi[Enqueue Dequeue]]]]]]]]]:=MemoryQueueReferenceCountStep.MemoryQueueReferenceCountStep.actual_controls q before after.
 rewrite Unobserved in Dequeue.
 change(MemoryQueueHistory.MemoryQueueHistory.dequeue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=false)in Dequeue.
 unfold EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels.
 rewrite Quiet Dequeue. destruct(MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after)));last reflexivity.
 exact(cats0 labels).
Qed.
Theorem quiet_unobserved_singleton q entry held:
 MemoryQueueReferenceDequeue.MemoryQueueReferenceDequeue.reference_valid q(ActualRegisterLane.ActualRegisterLane.lane_store after)=false ->
 MemoryQueueHistory.MemoryQueueHistory.enqueue(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=false ->
 EXMemoryReportQueueHistory.EXMemoryReportQueueHistory.advance_labels(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))entry[::held]=
 if MemoryQueueHistory.MemoryQueueHistory.normal(MemoryQueueHistory.MemoryQueueHistory.event_of q(ActualFlatEdgeView.ActualFlatEdgeView.view_state after))then[::held]else[::].
Proof. exact(quiet_unobserved_preserves q entry[::held]). Qed.
End Step.
Print Assumptions quiet_unobserved_preserves.
Print Assumptions quiet_unobserved_singleton.
End MemoryQueueReferenceHold.
