From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueuePointerFacts DUTQueueDequeueCanonical.
Module DUTQueueDequeueCanonicalOutputs.
Theorem actual_outputs choices phase previous inputs states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts (ActualRegisterLane.ActualRegisterLane.lane_store after)) :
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
 have [Head H]:=DUTQueuePointerFacts.DUTQueuePointerFacts.head_index _ facts.
 have [Tail T]:=DUTQueuePointerFacts.DUTQueuePointerFacts.tail_index _ facts.
 have [r0 [r1 [flush Frontier]]]:=DUTQueueDequeueCanonical.DUTQueueDequeueCanonical.actual_frontier _ _ _ _ _ after facts.
 exists r0,r1,flush. split; first exact Frontier.
 unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts.
 apply List.Forall_forall. move=> [identifier [typ word]] Member.
 exact (DUTQueueDequeueControl.DUTQueueDequeueControl.control_value choices phase [::] _ _ _ _ r0 r1 flush identifier typ word
 Head Tail Frontier (DUTQueueDequeueView.DUTQueueDequeueView.actual_equations _ _ _ _ _ after) Member).
Qed.
Print Assumptions actual_outputs.
End DUTQueueDequeueCanonicalOutputs.
