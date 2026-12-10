From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import DUTQueueAllowView DUTQueueOutputValidView DUTQueueControlWires ActualRegisterLane.
Module DUTQueueOutputValidActual.
Ltac wire_member := apply DUTQueueControlWires.DUTQueueControlWires.statement_pending; cbn [DUTQueueControlWires.DUTQueueControlWires.statements List.In]; tauto.
Ltac wire_type := apply DUTQueueControlWires.DUTQueueControlWires.field_type; cbn [DUTQueueControlWires.DUTQueueControlWires.typed_fields map List.In]; tauto.
Theorem actual_valids choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 let store:=ActualRegisterLane.ActualRegisterLane.lane_store after in
 let head:=to_nat (Store.acc (314%num) store) in
 let tail:=to_nat (Store.acc (312%num) store) in
 Store.acc (1296%num) store=[::head != tail] /\
 Store.acc (1184%num) store=[::(head != Nat.modulo (tail+1) 4) && (head != tail)].
Proof.
 cbn zeta.
 have [Head H]:=DUTQueueHeadIndex.DUTQueueHeadIndex.actual_head_index _ _ _ _ _ _ _ _ before after.
 have [Tail T]:=DUTQueuePacketIndex.DUTQueuePacketIndex.actual_tail_index _ _ _ _ _ _ _ _ before after.
 have Pointer : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) (ActualRegisterLane.ActualRegisterLane.lane_store after)
 (DUTQueueAllowControl.DUTQueueAllowControl.frontier (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))) (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)))).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTQueueAllowControl.DUTQueueAllowControl.frontier.
   apply List.Forall_cons; [split; [apply DUTQueueAllowView.DUTQueueAllowView.field_type; cbn [DUTQueueAllowView.DUTQueueAllowView.typed_fields List.In]; tauto|exact H]|].
   apply List.Forall_cons; [split; [apply DUTQueueAllowView.DUTQueueAllowView.field_type; cbn [DUTQueueAllowView.DUTQueueAllowView.typed_fields List.In]; tauto|exact T]|constructor]. }

 have F : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) (ActualRegisterLane.ActualRegisterLane.lane_store after)
 (DUTQueueOutputValidControl.DUTQueueOutputValidFirst.frontier (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))) (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)))) by exact Pointer.
 have V0:=DUTQueueOutputValidControl.DUTQueueOutputValidFirst.control_value choices phase [::] _ _ _ _ (1295%num) (Fuint 1)
 [::to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) != to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))]
 Head Tail F (DUTQueueOutputValidView.DUTQueueOutputValidFirstView.actual_equations _ _ _ _ _ after) ltac:(cbn [DUTQueueOutputValidControl.DUTQueueOutputValidFirst.targets List.In];tauto).
 have Index:=DUTQueueOutputValidControl.DUTQueueOutputValidFirst.control_value choices phase [::] _ _ _ _ (1887%num) (Fuint 2)
 (from_nat 2 (Nat.modulo (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))+1) 4))
 Head Tail F (DUTQueueOutputValidView.DUTQueueOutputValidFirstView.actual_equations _ _ _ _ _ after) ltac:(cbn [DUTQueueOutputValidControl.DUTQueueOutputValidFirst.targets List.In];tauto).
 have C0:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection after (1296%num) (1295%num) 1 ltac:(wire_member) ltac:(wire_type).
 rewrite (proj2 V0) in C0.
 have Valid0 : Store.acc (1296%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)=
 [::to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) != to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))].
 { rewrite C0. case: (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) != to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))); reflexivity. }
 have S : ValueFlowCertificates.ValueFlowCertificates.frontier_facts (ActualFlatEdgeView.ActualFlatEdgeView.view_types after) (ActualRegisterLane.ActualRegisterLane.lane_store after)
 (DUTQueueOutputValidControl.DUTQueueOutputValidSecond.frontier (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))) (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)))).
 { unfold ValueFlowCertificates.ValueFlowCertificates.frontier_facts,DUTQueueOutputValidControl.DUTQueueOutputValidSecond.frontier.
 apply List.Forall_cons; [split; [apply DUTQueueAllowView.DUTQueueAllowView.field_type; cbn [DUTQueueAllowView.DUTQueueAllowView.typed_fields List.In];tauto|exact H]|].
 apply List.Forall_cons; [exact Index|].
 apply List.Forall_cons; [split; [wire_type|exact Valid0]|constructor]. }
 have V1:=DUTQueueOutputValidControl.DUTQueueOutputValidSecond.control_value choices phase [::] _ _ _ _ (1183%num) (Fuint 1)
 [::(to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) != Nat.modulo (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))+1) 4) &&
 (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) != to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)))]
 Head Tail S (DUTQueueOutputValidView.DUTQueueOutputValidSecondView.actual_equations _ _ _ _ _ after) ltac:(cbn [DUTQueueOutputValidControl.DUTQueueOutputValidSecond.targets List.In];tauto).
 have C1:=ActualRegisterLane.ActualRegisterLane.lane_reference_connection after (1184%num) (1183%num) 1 ltac:(wire_member) ltac:(wire_type).
 split; first exact Valid0.
 rewrite C1 (proj2 V1). case: ((to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) != Nat.modulo (to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after))+1) 4) && (to_nat (Store.acc (314%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)) != to_nat (Store.acc (312%num) (ActualRegisterLane.ActualRegisterLane.lane_store after)))); reflexivity.
Qed.
Print Assumptions actual_valids.
End DUTQueueOutputValidActual.
