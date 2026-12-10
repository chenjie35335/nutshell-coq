From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import MemoryQueueAcceptedReportedWidth MemoryQueueAcceptedReportConditions DUTMemoryReportWidthRoute.
Module MemoryQueueAcceptedRetainedWidth.
Module A:=MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.
Module G:=MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.
Module R:=DUTMemoryReportWidthRoute.DUTMemoryReportWidthRoute.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module W:=MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Lemma accepted_port_width q choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (Q.enq_fire_wire q)(L.lane_store after))=false ->
 Store.acc (A.report_width q)(L.lane_store after)=C.fit(Fuint 7)(Store.acc (5%num)(L.lane_store after)).
Proof.
 move=> Enabled.
 have [Response Flags]:=G.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 have [Read Write]:=R.active_report_widths after Response.
 destruct q; cbn [A.report_width] in *.
 - exact (Read Flags).
 - exact (Write (proj1 Flags) (proj2 Flags)).
Qed.
Theorem accepted_retained_payload q choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (Q.enq_fire_wire q)(L.lane_store after))=false ->
 W.payload (A.width_field q)(L.lane_store after)=C.fit(Fuint 7)(Store.acc (5%num)(L.lane_store after)).
Proof.
 move=> Enabled.
 rewrite (A.enqueue_reported_width q choices p0 p1 older i0 s0 i1 s1 before after Enabled).
 rewrite (accepted_port_width q choices p0 p1 older i0 s0 i1 s1 before after Enabled) P.fit_idempotent.
 reflexivity.
Qed.
Theorem accepted_retained_cell q choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) e :
 LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1 [::NutCoreModel.lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 Store.acc (Q.enq_reg q)(L.lane_store after)=[::e] ->
 Store.acc (Q.enq_fire_wire q)(L.lane_store after)=[::true] ->
 forall address,W.cell (A.width_field q)(C.next_memories(V.view_state after)) address=
 if address==[::e] then C.fit(Fuint 7)(Store.acc (5%num)(L.lane_store after))
 else W.cell (A.width_field q)(W.old_memories s0) address.
Proof.
 move=> Run Pointer Fire address.
 have Enabled:is_zero(Store.acc (Q.enq_fire_wire q)(L.lane_store after))=false by rewrite Fire.
 rewrite (A.accepted_width_cell q choices p0 p1 older i0 s0 i1 s1 before after e Run Pointer Fire address).
 rewrite (accepted_port_width q choices p0 p1 older i0 s0 i1 s1 before after Enabled) P.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions accepted_retained_payload.
Print Assumptions accepted_retained_cell.
End MemoryQueueAcceptedRetainedWidth.
