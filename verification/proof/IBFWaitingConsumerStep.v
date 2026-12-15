From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IBFWaitingStateConsume IBFWaitTwoOffsetConsume IBFWaitingStateHold.
Module IBFWaitingConsumerStep.





Theorem actual_next{choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)wait3:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=IBFWaitingStateHold.IBFWaitingStateHold.waiting_state wait3 ->
 (lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store view))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store view)))=true ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=[::false] ->
 is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 Store.acc 51294%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 2(if wait3 then 0 else 1) /\
 (wait3=false ->Store.acc 51292%num(LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=from_nat 3 2).
Proof.
 move=>Before Fire Mask Reset. split.
 - exact(IBFWaitingStateConsume.IBFWaitingStateConsume.actual_next view wait3 Before Fire Mask Reset).
 - move=>WaitTwo. rewrite WaitTwo in Before.
   change(Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 2 2)in Before.
   exact(IBFWaitTwoOffsetConsume.IBFWaitTwoOffsetConsume.actual_next view Before Fire Mask Reset).
Qed.
Theorem actual_two_views choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)wait3:
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=IBFWaitingStateHold.IBFWaitingStateHold.waiting_state wait3 ->
 (lsb(Store.acc 46226%num(ActualRegisterLane.ActualRegisterLane.lane_store before))&&lsb(Store.acc 46490%num(ActualRegisterLane.ActualRegisterLane.lane_store before)))=true ->
 Store.acc 46488%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=[::false] ->
 is_zero(Store.acc 46571%num(ActualRegisterLane.ActualRegisterLane.lane_store before))=true ->
 Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 2(if wait3 then 0 else 1) /\
 (wait3=false ->Store.acc 51292%num(ActualRegisterLane.ActualRegisterLane.lane_store after)=from_nat 3 2).
Proof.
 move=>Before Fire Mask Reset. split.
 - exact(IBFWaitingStateConsume.IBFWaitingStateConsume.actual_two_views choices p0 p1 older i0 s0 i1 s1 before after wait3 Before Fire Mask Reset).
 - move=>WaitTwo. rewrite WaitTwo in Before.
   change(Store.acc 51294%num(ActualRegisterLane.ActualRegisterLane.lane_store before)=from_nat 2 2)in Before.
   exact(IBFWaitTwoOffsetConsume.IBFWaitTwoOffsetConsume.actual_two_views choices p0 p1 older i0 s0 i1 s1 before after Before Fire Mask Reset).
Qed.
Print Assumptions actual_two_views.
End IBFWaitingConsumerStep.
