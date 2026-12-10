From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueuePointerFacts DUTQueueEnqueueCanonical.
Module DUTQueueEnqueueCanonicalOutputs.
Theorem actual_outputs choices phase previous inputs states
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)
 (facts:DUTQueuePointerFacts.DUTQueuePointerFacts.pointer_facts (ActualRegisterLane.ActualRegisterLane.lane_store after)) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 let available:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow
 (to_nat (Store.acc (314%num) store)) (to_nat (Store.acc (312%num) store)) in
 exists v0 v1,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store
 (DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier available v0 v1) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store
 (DUTQueueEnqueueControl.DUTQueueEnqueueControl.targets available v0 v1).
Proof.
 cbn zeta.
 have [v0 [v1 Frontier]]:=DUTQueueEnqueueCanonical.DUTQueueEnqueueCanonical.actual_frontier _ _ _ _ _ after facts.
 exists v0,v1. split; first exact Frontier.
 unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts.
 apply List.Forall_forall. move=> [identifier [typ word]] Member.
 exact (DUTQueueEnqueueControl.DUTQueueEnqueueControl.control_value choices phase [::] _ _ _ v0 v1 identifier typ word
 Frontier (DUTQueueEnqueueView.DUTQueueEnqueueView.actual_equations _ _ _ _ _ after) Member).
Qed.
Print Assumptions actual_outputs.
End DUTQueueEnqueueCanonicalOutputs.
