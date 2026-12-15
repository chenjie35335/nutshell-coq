From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTMemoryQueueReportedWidth MemoryQueueControlEdge MemoryQueueControlBindings MemoryQueueStateCarry MemoryQueueAcceptedWrite MemoryQueueEnqueueView MemoryQueueWriterBindings.
Module MemoryQueueAcceptedReportedWidth.








Definition width_field q := match q with NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>NutProof.MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth|NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>NutProof.MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth end.
Definition report_width q : VarOrder.T := match q with NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>8448%num|NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>8440%num end.
Local Opaque NutCoreModel.lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma enqueue_needs_input q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 is_zero(Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false.
Proof.
 move=> Enabled.
 have [e Ve]:=NutProof.MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 s0 i1 s1 before after (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q).
 have [d Vd]:=NutProof.MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 s0 i1 s1 before after (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q).
 have [f Vf]:=NutProof.MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 s0 i1 s1 before after (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q).
 have [iv Vi]:=NutProof.MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit after (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid q) (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.input_source q)
 ltac:(destruct q;cbn [NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.input_source NutProof.MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In];tauto)
 ltac:(destruct q;cbn [NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.input_valid NutProof.MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In];tauto).
 have [ready Vr]:=NutProof.MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit after (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready q) (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.ready_source q)
 ltac:(destruct q;cbn [NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.ready_source NutProof.MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In];tauto)
 ltac:(destruct q;cbn [NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.output_ready NutProof.MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In];tauto).
 have [_ [_ [_ [Fire Rest]]]]:=NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.combinational q choices p1 s0 i1 s1 after e d f iv ready Ve Vd Vf Vi Vr.
 rewrite Fire in Enabled.
 destruct iv; first by rewrite Vi.
 unfold NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire in Enabled. rewrite andbF in Enabled. discriminate Enabled.
Qed.
Theorem enqueue_reported_width q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false ->
 NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload (width_field q) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (report_width q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=> Enabled. have Input:=enqueue_needs_input q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 destruct q.
 - exact (DUTMemoryQueueReportedWidth.DUTMemoryQueueReportedWidth.load_reported_payload after Input).
 - exact (DUTMemoryQueueReportedWidth.DUTMemoryQueueReportedWidth.store_reported_payload after Input).
Qed.
Theorem accepted_width_cell q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) e :
 LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1 [::NutCoreModel.lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::e] ->
 Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true] ->
 forall address,NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.cell (width_field q) (firrtl.LoCircuit.LoCircuit.next_memories (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) address=
 if address==[::e] then firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (report_width q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) else NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.cell (width_field q) (NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories s0) address.
Proof.
 move=> Run Pointer Fire address.
 have Pointer':Store.acc (MemoryQueueEnqueueView.MemoryQueueEnqueueView.pointer (width_field q))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::e].
 { destruct q;exact Pointer. }
 have Fire':Store.acc (MemoryQueueEnqueueView.MemoryQueueEnqueueView.fire (width_field q))(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)=[::true].
 { destruct q;exact Fire. }
 have Rule:=NutProof.MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.actual_accepted_write (width_field q) choices p1 s0 i1 s1 after e true Run Pointer' Fire'.
 have Enabled:is_zero(Store.acc (NutProof.MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after))=false by rewrite Fire.
 have Payload:=enqueue_reported_width q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 rewrite (Rule address) Payload. reflexivity.
Qed.
Print Assumptions enqueue_reported_width.
Print Assumptions accepted_width_cell.
End MemoryQueueAcceptedReportedWidth.
