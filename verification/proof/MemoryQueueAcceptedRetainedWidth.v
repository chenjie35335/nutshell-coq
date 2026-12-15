From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import MemoryQueueAcceptedReportedWidth MemoryQueueAcceptedReportConditions DUTMemoryReportWidthRoute.
Module MemoryQueueAcceptedRetainedWidth.









Lemma accepted_port_width q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 Store.acc (NutProof.MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.report_width q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=> Enabled.
 have [Response Flags]:=NutProof.MemoryQueueAcceptedReportConditions.MemoryQueueAcceptedReportConditions.accepted_conditions q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 have [Read Write]:=NutProof.DUTMemoryReportWidthRoute.DUTMemoryReportWidthRoute.active_report_widths after Response.
 destruct q; cbn [NutProof.MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.report_width] in *.
 - exact (Read Flags).
 - exact (Write (proj1 Flags) (proj2 Flags)).
Qed.
Theorem accepted_retained_payload q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload (NutProof.MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=> Enabled.
 rewrite (NutProof.MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.enqueue_reported_width q choices p0 p1 older i0 s0 i1 s1 before after Enabled).
 rewrite (accepted_port_width q choices p0 p1 older i0 s0 i1 s1 before after Enabled) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Theorem accepted_retained_cell q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) e :
 LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1 [::NutCoreModel.lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::e] ->
 Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] ->
 forall address,NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.cell (NutProof.MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)(firrtl.LoCircuit.LoCircuit.next_memories(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) address=
 if address==[::e] then firrtl.LoCircuit.LoCircuit.fit(Fuint 7)(Store.acc (5%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))
 else NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.cell (NutProof.MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.width_field q)(NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories s0) address.
Proof.
 move=> Run Pointer Fire address.
 have Enabled:is_zero(Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false by rewrite Fire.
 rewrite (NutProof.MemoryQueueAcceptedReportedWidth.MemoryQueueAcceptedReportedWidth.accepted_width_cell q choices p0 p1 older i0 s0 i1 s1 before after e Run Pointer Fire address).
 rewrite (accepted_port_width q choices p0 p1 older i0 s0 i1 s1 before after Enabled) NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 reflexivity.
Qed.
Print Assumptions accepted_retained_payload.
Print Assumptions accepted_retained_cell.
End MemoryQueueAcceptedRetainedWidth.
