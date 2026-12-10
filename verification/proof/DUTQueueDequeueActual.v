From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueOutputValidActual DUTQueueFlushView DUTQueueDequeueView EffectiveWriteIntent.
Module DUTQueueDequeueActual.
Ltac wire_member := apply DUTQueueControlWires.DUTQueueControlWires.statement_pending; cbn [DUTQueueControlWires.DUTQueueControlWires.statements List.In]; tauto.
Ltac wire_type := apply DUTQueueControlWires.DUTQueueControlWires.field_type; cbn [DUTQueueControlWires.DUTQueueControlWires.typed_fields map List.In]; tauto.
Theorem actual_frontier choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 let head:=to_nat (Store.acc (314%num) store) in
 let tail:=to_nat (Store.acc (312%num) store) in
 exists r0 r1 flush, ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store (DUTQueueDequeueControl.DUTQueueDequeueControl.frontier head tail r0 r1 flush).
Proof.
 cbn zeta.
 have [Head H]:=DUTQueueHeadIndex.DUTQueueHeadIndex.actual_head_index _ _ _ _ _ _ _ _ before after.
 have [Tail T]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index _ _ _ _ _ _ _ _ before after.
 have [Valid0 Valid1]:=DUTQueueOutputValidActual.DUTQueueOutputValidActual.actual_valids _ _ _ _ _ _ _ _ before after.
 have [FlushType [flush Flush]]:=DUTQueueFlushView.DUTQueueFlushView.actual_flush after.
 have [r0 R0]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit after (1885%num) (8176%num) ltac:(wire_member) ltac:(wire_type).
 have [r1 R1]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit after (1884%num) (8175%num) ltac:(wire_member) ltac:(wire_type).
 exists r0,r1,flush. unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTQueueDequeueControl.DUTQueueDequeueControl.frontier.
 apply List.Forall_cons; [split; [apply DUTQueueAllowView.DUTQueueAllowView.field_type; cbn [DUTQueueAllowView.DUTQueueAllowView.typed_fields List.In];tauto|exact H]|].
 apply List.Forall_cons; [split; [apply DUTQueueAllowView.DUTQueueAllowView.field_type; cbn [DUTQueueAllowView.DUTQueueAllowView.typed_fields List.In];tauto|exact T]|].
 apply List.Forall_cons; [split; [wire_type|exact R0]|].
 apply List.Forall_cons; [split; [wire_type|exact R1]|].
 apply List.Forall_cons; [split; [wire_type|exact Valid0]|].
 apply List.Forall_cons; [split; [wire_type|exact Valid1]|].
 apply List.Forall_cons; [split; [exact FlushType|exact Flush]|constructor].
Qed.
Print Assumptions actual_frontier.
End DUTQueueDequeueActual.
