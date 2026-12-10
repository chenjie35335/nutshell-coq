From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueAllowView DUTQueueReadyView DUTQueueControlWires DUTQueueEnqueueView EffectiveWriteIntent.
Module DUTQueueEnqueueActual.
Ltac wire_member := apply DUTQueueControlWires.DUTQueueControlWires.statement_pending; cbn [DUTQueueControlWires.DUTQueueControlWires.statements List.In]; tauto.
Ltac wire_type := apply DUTQueueControlWires.DUTQueueControlWires.field_type; cbn [DUTQueueControlWires.DUTQueueControlWires.typed_fields map List.In]; tauto.
Theorem actual_frontier choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 let head:=to_nat (Store.acc (314%num) store) in
 let tail:=to_nat (Store.acc (312%num) store) in
 exists v0 v1, ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) store
 (DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow head tail) v0 v1).
Proof.
 cbn zeta.
 have [Head H]:=DUTQueueHeadIndex.DUTQueueHeadIndex.actual_head_index _ _ _ _ _ _ _ _ before after.
 have [Tail T]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index _ _ _ _ _ _ _ _ before after.
 have Pointer : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) (ActualRegisterLane.ActualRegisterLane.lane_store after)
 (DUTQueueAllowControl.DUTQueueAllowControl.frontier (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))) (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)))).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTQueueAllowControl.DUTQueueAllowControl.frontier.
   apply List.Forall_cons; [split; [apply DUTQueueAllowView.DUTQueueAllowView.field_type; cbn [DUTQueueAllowView.DUTQueueAllowView.typed_fields List.In]; tauto|exact H]|].
   apply List.Forall_cons; [split; [apply DUTQueueAllowView.DUTQueueAllowView.field_type; cbn [DUTQueueAllowView.DUTQueueAllowView.typed_fields List.In]; tauto|exact T]|constructor]. }
 have HC:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ DUTQueueAllowControl.DUTQueueAllowControl.certificate (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four _ Head).
 have TC:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.all_member _ _ _ HC (QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.in_four _ Tail).
 have [AllowType AllowValue]:=ValueFlowTypedTargets.ValueFlowTypedTargets.checked_typed_value_target_sound _ _ _ _ _ choices phase [::] _ _ Pointer (DUTQueueAllowView.DUTQueueAllowView.actual_equations _ _ _ _ _ after) TC.
 have [v0 V0]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit after (2223%num) (46711%num) ltac:(wire_member) ltac:(wire_type).
 have [v1 V1]:=EffectiveWriteIntent.EffectiveWriteIntent.connection_bit after (2221%num) (46655%num) ltac:(wire_member) ltac:(wire_type).
 set available:=QueueRingWrittenAlgebra.QueueRingWrittenAlgebra.allow (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))) (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))) .
 have ReadyFrontier : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) (ActualRegisterLane.ActualRegisterLane.lane_store after) (DUTQueueReadyControl.DUTQueueReadyControl.frontier available v0 v1).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTQueueReadyControl.DUTQueueReadyControl.frontier.
   apply List.Forall_cons; [split; [wire_type|exact V0]|].
   apply List.Forall_cons; [split; [wire_type|exact V1]|].
   apply List.Forall_cons; [split; assumption|constructor]. }
 have R0:=DUTQueueReadyControl.DUTQueueReadyControl.control_value choices phase [::] _ _ available v0 v1 (1331%num) (Fuint 1) [::available || ~~v0]
 ReadyFrontier (DUTQueueReadyView.DUTQueueReadyView.actual_equations _ _ _ _ _ after) ltac:(cbn [DUTQueueReadyControl.DUTQueueReadyControl.targets List.In];tauto).
 have R1:=DUTQueueReadyControl.DUTQueueReadyControl.control_value choices phase [::] _ _ available v0 v1 (1329%num) (Fuint 1) [::available || ~~v1]
 ReadyFrontier (DUTQueueReadyView.DUTQueueReadyView.actual_equations _ _ _ _ _ after) ltac:(cbn [DUTQueueReadyControl.DUTQueueReadyControl.targets List.In];tauto).
 have C0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection after (1332%num) (1331%num) 1 ltac:(wire_member) ltac:(wire_type).
 have C1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection after (1330%num) (1329%num) 1 ltac:(wire_member) ltac:(wire_type).
 rewrite (proj2 R0) in C0. rewrite (proj2 R1) in C1.
 have Ready0 : Store.acc (1332%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=[::available || ~~v0].
 { rewrite C0. destruct available,v0; reflexivity. }
 have Ready1 : Store.acc (1330%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=[::available || ~~v1].
 { rewrite C1. destruct available,v1; reflexivity. }
 exists v0,v1. unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTQueueEnqueueControl.DUTQueueEnqueueControl.frontier.
 apply List.Forall_cons; [split; [wire_type|exact V0]|].
 apply List.Forall_cons; [split; [wire_type|exact V1]|].
 apply List.Forall_cons; [split; [wire_type|exact Ready0]|].
 apply List.Forall_cons; [split; [wire_type|exact Ready1]|constructor].
Qed.
Print Assumptions actual_frontier.
End DUTQueueEnqueueActual.
