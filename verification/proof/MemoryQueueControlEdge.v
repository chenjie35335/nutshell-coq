From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView MemoryQueueControlStep MemoryQueueControlBindings MemoryQueueStateBindings MemoryQueueStateCarry MemoryQueueOccupancy.
Module MemoryQueueControlEdge.


Inductive queue := LoadQueue | StoreQueue.
Definition enq_lane q := match q with LoadQueue=>MemoryQueueStateBindings.MemoryQueueStateBindings.LoadEnq | StoreQueue=>MemoryQueueStateBindings.MemoryQueueStateBindings.StoreEnq end.
Definition deq_lane q := match q with LoadQueue=>MemoryQueueStateBindings.MemoryQueueStateBindings.LoadDeq | StoreQueue=>MemoryQueueStateBindings.MemoryQueueStateBindings.StoreDeq end.
Definition full_lane q := match q with LoadQueue=>MemoryQueueStateBindings.MemoryQueueStateBindings.LoadFull | StoreQueue=>MemoryQueueStateBindings.MemoryQueueStateBindings.StoreFull end.
Definition enq_reg q := MemoryQueueStateBindings.MemoryQueueStateBindings.reg (enq_lane q).
Definition deq_reg q := MemoryQueueStateBindings.MemoryQueueStateBindings.reg (deq_lane q).
Definition full_reg q := MemoryQueueStateBindings.MemoryQueueStateBindings.reg (full_lane q).
Definition enq_node q := MemoryQueueStateBindings.MemoryQueueStateBindings.next_node (enq_lane q).
Definition deq_node q := MemoryQueueStateBindings.MemoryQueueStateBindings.next_node (deq_lane q).
Definition full_node q := MemoryQueueStateBindings.MemoryQueueStateBindings.next_node (full_lane q).
Definition reset_wire q := MemoryQueueStateBindings.MemoryQueueStateBindings.reset (enq_lane q).
Definition input_valid q : VarOrder.T := match q with LoadQueue=>9294%num | StoreQueue=>9211%num end.
Definition input_source q : VarOrder.T := match q with LoadQueue=>8838%num | StoreQueue=>8826%num end.
Definition output_ready q : VarOrder.T := match q with LoadQueue=>9290%num | StoreQueue=>9207%num end.
Definition ready_source q : VarOrder.T := match q with LoadQueue=>8830%num | StoreQueue=>8818%num end.
Definition enq_fire_wire q : VarOrder.T := match q with LoadQueue=>9358%num | StoreQueue=>9275%num end.
Definition deq_fire_wire q : VarOrder.T := match q with LoadQueue=>9360%num | StoreQueue=>9277%num end.
Definition enq_fire e d f iv := negb (MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f) && iv.
Definition deq_fire e d f ready := ready && negb (MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f).
Lemma fire_guards e d f iv ready :
 (enq_fire e d f iv = true -> MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f=false) /\
 (deq_fire e d f ready = true -> MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f=false).
Proof. destruct e,d,f,iv,ready; vm_compute; intuition discriminate. Qed.
Lemma combinational q choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e d f iv ready :
 Store.acc (enq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (deq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::d] ->
 Store.acc (full_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::f] ->
 Store.acc (input_valid q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::iv] ->
 Store.acc (output_ready q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::ready] ->
 TE.vtyp (enq_node q) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 TE.vtyp (deq_node q) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 TE.vtyp (full_node q) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 1 /\
 Store.acc (enq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::enq_fire e d f iv] /\
 Store.acc (deq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::deq_fire e d f ready] /\
 Store.acc (enq_node q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::xorb e (enq_fire e d f iv)] /\
 Store.acc (deq_node q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::xorb d (deq_fire e d f ready)] /\
 Store.acc (full_node q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::MemoryQueueOccupancy.MemoryQueueOccupancy.next_maybe_full f (enq_fire e d f iv) (deq_fire e d f ready)].
Proof.
 destruct q.
 - exact (MemoryQueueControlStep.MemoryQueueControlStep.load_combinational_control choices phase previous inputs states view e d f iv ready).
 - exact (MemoryQueueControlStep.MemoryQueueControlStep.store_combinational_control choices phase previous inputs states view e d f iv ready).
Qed.
(* Two actual successive successful edge views suffice: current state bits
   come from the preceding fitted register state, input valid/ready bits from
   their actual fitted connections. Reset clears the next occupancy.
   This does not assert that reference requests always find a queue head. *)
Theorem successful_control_edge q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 exists e d f iv ready,
 let E := enq_fire e d f iv in
 let D := deq_fire e d f ready in
 let normal := is_zero (Store.acc (reset_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))) in
 let ne := if normal then xorb e E else false in
 let nd := if normal then xorb d D else false in
 let nf := if normal then MemoryQueueOccupancy.MemoryQueueOccupancy.next_maybe_full f E D else false in
 Store.acc (enq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::e] /\
 Store.acc (deq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::d] /\
 Store.acc (full_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::f] /\
 Store.acc (enq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::E] /\
 Store.acc (deq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::D] /\
 Store.acc (enq_reg q) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::ne] /\
 Store.acc (deq_reg q) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::nd] /\
 Store.acc (full_reg q) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=[::nf] /\
 (E=true -> MemoryQueueOccupancy.MemoryQueueOccupancy.full e d f=false) /\
 (D=true -> MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f=false) /\
 MemoryQueueOccupancy.MemoryQueueOccupancy.count ne nd nf =
 (if normal then (MemoryQueueOccupancy.MemoryQueueOccupancy.count e d f +
 MemoryQueueOccupancy.MemoryQueueOccupancy.bit_count E - MemoryQueueOccupancy.MemoryQueueOccupancy.bit_count D)%Z else 0%Z).
Proof.
 have [e Ve] := MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 s0 i1 s1 before after (enq_lane q).
 have [d Vd] := MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 s0 i1 s1 before after (deq_lane q).
 have [f Vf] := MemoryQueueStateCarry.MemoryQueueStateCarry.current_bit choices p0 p1 older i0 s0 i1 s1 before after (full_lane q).
 have [iv Vi] := MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit after (input_valid q) (input_source q)
 ltac:(destruct q; cbn [input_valid input_source MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In]; tauto)
 ltac:(destruct q; cbn [input_valid MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In]; tauto).
 have [ready Vr] := MemoryQueueStateCarry.MemoryQueueStateCarry.connection_bit after (output_ready q) (ready_source q)
 ltac:(destruct q; cbn [output_ready ready_source MemoryQueueControlBindings.MemoryQueueControlBindings.statements List.In]; tauto)
 ltac:(destruct q; cbn [output_ready MemoryQueueControlBindings.MemoryQueueControlBindings.wires List.In]; tauto).
 have [Te [Td [Tf [FE [FD [NE [ND NF]]]]]]] := combinational q choices p1 s0 i1 s1 after e d f iv ready Ve Vd Vf Vi Vr.
 have CE := MemoryQueueControlStep.MemoryQueueControlStep.lane_next_from_control after (enq_lane q) _ Te NE.
 have CD := MemoryQueueControlStep.MemoryQueueControlStep.lane_next_from_control after (deq_lane q) _ Td ND.
 have CF := MemoryQueueControlStep.MemoryQueueControlStep.lane_next_from_control after (full_lane q) _ Tf NF.
 have ResetD : MemoryQueueStateBindings.MemoryQueueStateBindings.reset (deq_lane q)=reset_wire q by destruct q.
 have ResetF : MemoryQueueStateBindings.MemoryQueueStateBindings.reset (full_lane q)=reset_wire q by destruct q.
 rewrite ResetD in CD. rewrite ResetF in CF.
 have [GE GD] := fire_guards e d f iv ready.
 exists e,d,f,iv,ready. cbn zeta.
 repeat split; try assumption.
 destruct (is_zero (Store.acc (reset_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)))) eqn:Normal; last reflexivity.
 exact (MemoryQueueOccupancy.MemoryQueueOccupancy.count_step e d f (enq_fire e d f iv) (deq_fire e d f ready) GE GD).
Qed.
Print Assumptions successful_control_edge.
End MemoryQueueControlEdge.
