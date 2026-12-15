From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView MemoryQueueControlEdge MemoryQueueAcceptedWrite MemoryQueueWriterBindings MemoryQueueEnqueueView MemoryQueueOrder.
Module MemoryQueueContentsEdge.



Definition fields q : seq MemoryQueueWriterBindings.MemoryQueueWriterBindings.field := match q with
 | MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue=>[::MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth;MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadAddress]
 | MemoryQueueControlEdge.MemoryQueueControlEdge.StoreQueue=>[::MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth;MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData;MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress] end.
Definition tuple q memories addr := map (fun f=>MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.cell f memories [::addr]) (fields q).
Definition incoming q store := map (fun f=>MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload f store) (fields q).
Lemma field_pointer q f : List.In f (fields q) -> MemoryQueueEnqueueView.MemoryQueueEnqueueView.pointer f=MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q.
Proof. destruct q; cbn [fields List.In]; intros Member; repeat destruct Member as [<-|Member]; try contradiction; reflexivity. Qed.
Lemma field_fire q f : List.In f (fields q) -> MemoryQueueEnqueueView.MemoryQueueEnqueueView.fire f=MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q.
Proof. destruct q; cbn [fields List.In]; intros Member; repeat destruct Member as [<-|Member]; try contradiction; reflexivity. Qed.
Theorem tuple_update q choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e E :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false=Some states ->
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] ->
 forall addr, tuple q (firrtl.LoCircuit.LoCircuit.next_memories (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) addr =
 MemoryQueueOrder.MemoryQueueOrder.written e E (incoming q (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) (tuple q (MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)) addr.
Proof.
 move=> Run Ptr Fire addr.
 have Each f (Member:List.In f (fields q)) := MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.actual_accepted_write f choices phase previous inputs states view e E Run
 ltac:(rewrite (field_pointer q f Member); exact Ptr)
 ltac:(rewrite (field_fire q f Member); exact Fire) [::addr].
 unfold tuple, incoming, MemoryQueueOrder.MemoryQueueOrder.written.
 destruct E,addr,e; cbn [andb Bool.eqb]; apply List.map_ext_in; intros f Member;
 exact (Each f Member).
Qed.
(* The list contains the actual RAM tuple in circular FIFO order. Reset
   empties the list through controls, without requiring RAM cells to clear. *)
Theorem successful_contents_edge q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 exists e d f iv ready,
 let E:=MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire e d f iv in let D:=MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire e d f ready in
 let normal:=is_zero (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))) in
 let ne:=if normal then xorb e E else false in
 let nd:=if normal then xorb d D else false in
 let nf:=if normal then MemoryQueueOccupancy.MemoryQueueOccupancy.next_maybe_full f E D else false in
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::e] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::d] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::f] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::E] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::D] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::ne] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::nd] /\
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::nf] /\
 MemoryQueueOrder.MemoryQueueOrder.contents ne nd nf (tuple q (firrtl.LoCircuit.LoCircuit.next_memories (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))) =
 if normal then
 (if D then behead (MemoryQueueOrder.MemoryQueueOrder.contents e d f (tuple q (firrtl.LoCircuit.LoCircuit.next_memories (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))))
 else MemoryQueueOrder.MemoryQueueOrder.contents e d f (tuple q (firrtl.LoCircuit.LoCircuit.next_memories (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))) ++
 (if E then [::incoming q (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))] else [::])
 else [::].
Proof.
 move=> Run.
 have [e [d [f [iv [ready Facts]]]]] := MemoryQueueControlEdge.MemoryQueueControlEdge.successful_control_edge q choices p0 p1 older i0 s0 i1 s1 before after.
 cbn zeta in Facts.
 destruct Facts as [Ve [Vd [Vf [FE [FD [NE [ND [NF [GE [GD Count]]]]]]]]]].
 have Update := tuple_update q choices p1 s0 i1 s1 after e (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire e d f iv) Run Ve FE.
 unfold MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories in Update. rewrite (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before) in Update.
 exists e,d,f,iv,ready. cbn zeta.
 repeat split; try assumption.
 destruct (is_zero (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)))) eqn:Normal; last reflexivity.
 rewrite (MemoryQueueOrder.MemoryQueueOrder.contents_ext _ _ _ _ _ Update).
 exact (MemoryQueueOrder.MemoryQueueOrder.contents_step e d f (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire e d f iv) (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire e d f ready)
 (incoming q (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))) (tuple q (firrtl.LoCircuit.LoCircuit.next_memories (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before))) GE GD).
Qed.
Print Assumptions tuple_update.
Print Assumptions successful_contents_edge.
End MemoryQueueContentsEdge.
