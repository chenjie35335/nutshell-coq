From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import DUTMemoryQueueReportedWidth MemoryQueueControlEdge MemoryQueueControlBindings MemoryQueueStateCarry MemoryQueueAcceptedWrite MemoryQueueEnqueueView MemoryQueueWriterBindings.
Module MemoryQueueAcceptedReportedWidth.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Module S:=MemoryQueueStateCarry.MemoryQueueStateCarry.
Module B:=MemoryQueueControlBindings.MemoryQueueControlBindings.
Module M:=MemoryQueueWriterBindings.MemoryQueueWriterBindings.
Module W:=MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.
Definition width_field q := match q with Q.LoadQueue=>M.LoadWidth|Q.StoreQueue=>M.StoreWidth end.
Definition report_width q : VarOrder.T := match q with Q.LoadQueue=>8448%num|Q.StoreQueue=>8440%num end.
Local Opaque NutCoreModel.lo_module_0_stmts C.pending C.reg_ids C.type_env LoFormalCircuit.LoFormalCircuit.eval_module.
Lemma enqueue_needs_input q choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (Q.enq_fire_wire q)(L.lane_store after))=false ->
 is_zero(Store.acc (Q.input_valid q)(L.lane_store after))=false.
Proof.
 move=> Enabled.
 have [e Ve]:=S.current_bit choices p0 p1 older i0 s0 i1 s1 before after (Q.enq_lane q).
 have [d Vd]:=S.current_bit choices p0 p1 older i0 s0 i1 s1 before after (Q.deq_lane q).
 have [f Vf]:=S.current_bit choices p0 p1 older i0 s0 i1 s1 before after (Q.full_lane q).
 have [iv Vi]:=S.connection_bit after (Q.input_valid q) (Q.input_source q)
 ltac:(destruct q;cbn [Q.input_valid Q.input_source B.statements List.In];tauto)
 ltac:(destruct q;cbn [Q.input_valid B.wires List.In];tauto).
 have [ready Vr]:=S.connection_bit after (Q.output_ready q) (Q.ready_source q)
 ltac:(destruct q;cbn [Q.output_ready Q.ready_source B.statements List.In];tauto)
 ltac:(destruct q;cbn [Q.output_ready B.wires List.In];tauto).
 have [_ [_ [_ [Fire Rest]]]]:=Q.combinational q choices p1 s0 i1 s1 after e d f iv ready Ve Vd Vf Vi Vr.
 rewrite Fire in Enabled.
 destruct iv; first by rewrite Vi.
 unfold Q.enq_fire in Enabled. rewrite andbF in Enabled. discriminate Enabled.
Qed.
Theorem enqueue_reported_width q choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) :
 is_zero(Store.acc (Q.enq_fire_wire q)(L.lane_store after))=false ->
 W.payload (width_field q) (L.lane_store after)=C.fit (Fuint 7)(Store.acc (report_width q)(L.lane_store after)).
Proof.
 move=> Enabled. have Input:=enqueue_needs_input q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 destruct q.
 - exact (DUTMemoryQueueReportedWidth.DUTMemoryQueueReportedWidth.load_reported_payload after Input).
 - exact (DUTMemoryQueueReportedWidth.DUTMemoryQueueReportedWidth.store_reported_payload after Input).
Qed.
Theorem accepted_width_cell q choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0) (after:V.edge_view choices p1 s0 i1 s1) e :
 LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1 [::NutCoreModel.lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 Store.acc (Q.enq_reg q)(L.lane_store after)=[::e] ->
 Store.acc (Q.enq_fire_wire q)(L.lane_store after)=[::true] ->
 forall address,W.cell (width_field q) (C.next_memories (V.view_state after)) address=
 if address==[::e] then C.fit (Fuint 7)(Store.acc (report_width q)(L.lane_store after)) else W.cell (width_field q) (W.old_memories s0) address.
Proof.
 move=> Run Pointer Fire address.
 have Pointer':Store.acc (MemoryQueueEnqueueView.MemoryQueueEnqueueView.pointer (width_field q))(L.lane_store after)=[::e].
 { destruct q;exact Pointer. }
 have Fire':Store.acc (MemoryQueueEnqueueView.MemoryQueueEnqueueView.fire (width_field q))(L.lane_store after)=[::true].
 { destruct q;exact Fire. }
 have Rule:=W.actual_accepted_write (width_field q) choices p1 s0 i1 s1 after e true Run Pointer' Fire'.
 have Enabled:is_zero(Store.acc (Q.enq_fire_wire q)(L.lane_store after))=false by rewrite Fire.
 have Payload:=enqueue_reported_width q choices p0 p1 older i0 s0 i1 s1 before after Enabled.
 rewrite (Rule address) Payload. reflexivity.
Qed.
Print Assumptions enqueue_reported_width.
Print Assumptions accepted_width_cell.
End MemoryQueueAcceptedReportedWidth.
