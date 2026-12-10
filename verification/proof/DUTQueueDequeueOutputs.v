From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueDequeueActual.
Module DUTQueueDequeueOutputs.
Theorem actual_outputs choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 let head:=to_nat (Store.acc (314%num) store) in
 let tail:=to_nat (Store.acc (312%num) store) in
 exists r0 r1 flush,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store
 (DUTQueueDequeueControl.DUTQueueDequeueControl.frontier head tail r0 r1 flush) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store
 (DUTQueueDequeueControl.DUTQueueDequeueControl.targets head tail r0 r1 flush).
Proof.
 cbn zeta.
 have [Head H]:=DUTQueueHeadIndex.DUTQueueHeadIndex.actual_head_index _ _ _ _ _ _ _ _ before after.
 have [Tail T]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index _ _ _ _ _ _ _ _ before after.
 have [r0 [r1 [flush Frontier]]]:=DUTQueueDequeueActual.DUTQueueDequeueActual.actual_frontier _ _ _ _ _ _ _ _ before after.
 exists r0,r1,flush. split; first exact Frontier.
 unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts.
 apply List.Forall_forall. move=> [identifier [typ word]] Member.
 exact (DUTQueueDequeueControl.DUTQueueDequeueControl.control_value choices phase [::] _ _ _ _ r0 r1 flush identifier typ word
 Head Tail Frontier (DUTQueueDequeueView.DUTQueueDequeueView.actual_equations _ _ _ _ _ after) Member).
Qed.
Print Assumptions actual_outputs.
End DUTQueueDequeueOutputs.
