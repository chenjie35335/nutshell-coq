From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane MemoryQueueStateBindings MemoryQueueStateCarry MemoryQueueReset MemoryQueueControlEdge MemoryQueueContentsEdge MemoryQueueOrder.
Module MemoryQueueHistory.




Definition next_contents q (state:firrtl.LoCircuit.LoCircuit.module_state) :=
 MemoryQueueOrder.MemoryQueueOrder.contents (lsb (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_reg q) (firrtl.LoCircuit.LoCircuit.next_registers state)))
 (lsb (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q) (firrtl.LoCircuit.LoCircuit.next_registers state)))
 (lsb (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.full_reg q) (firrtl.LoCircuit.LoCircuit.next_registers state)))
 (MemoryQueueContentsEdge.MemoryQueueContentsEdge.tuple q (firrtl.LoCircuit.LoCircuit.next_memories state)).
Record event := Event { normal:bool; enqueue:bool; dequeue:bool; payload:seq bits }.
Definition event_of q (state:firrtl.LoCircuit.LoCircuit.module_state) := Event
 (is_zero (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q) (firrtl.LoCircuit.LoCircuit.current_values state)))
 (lsb (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values state)))
 (lsb (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_fire_wire q) (firrtl.LoCircuit.LoCircuit.current_values state)))
 (MemoryQueueContentsEdge.MemoryQueueContentsEdge.incoming q (firrtl.LoCircuit.LoCircuit.current_values state)).
Definition advance (ev:event) words := if normal ev then
 (if dequeue ev then behead words else words) ++ (if enqueue ev then [::payload ev] else [::]) else [::].
Definition fold_events events words := foldl (fun words ev=>advance ev words) words events.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env.
Lemma current_carry choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) lane :
 Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after))=
 Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 exact (ActualRegisterLane.ActualRegisterLane.lane_current_carry after (MemoryQueueStateBindings.MemoryQueueStateBindings.reg lane) 1
 (MemoryQueueStateBindings.MemoryQueueStateBindings.clock lane) (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_prefix lane) (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_suffix lane) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before)
 (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_split lane) (MemoryQueueStateBindings.MemoryQueueStateBindings.decl_after lane) (MemoryQueueStateCarry.MemoryQueueStateCarry.pending_frame lane)).
Qed.
Theorem successful_state_step q choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0) (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices p1 1 [::lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 next_contents q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)=advance (event_of q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) (next_contents q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 move=> Run.
 have [e [d [f [iv [ready Facts]]]]] := MemoryQueueContentsEdge.MemoryQueueContentsEdge.successful_contents_edge q choices p0 p1 older i0 s0 i1 s1 before after Run.
 cbn zeta in Facts.
 destruct Facts as [Ve [Vd [Vf [FE [FD [NE [ND [NF Order]]]]]]]].
 rewrite (current_carry choices p0 p1 older i0 s0 i1 s1 before after (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q)) in Ve.
 rewrite (current_carry choices p0 p1 older i0 s0 i1 s1 before after (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q)) in Vd.
 rewrite (current_carry choices p0 p1 older i0 s0 i1 s1 before after (MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q)) in Vf.
 unfold next_contents, advance, event_of. cbn [normal enqueue dequeue payload].
 rewrite NE ND NF Ve Vd Vf FE FD.
 exact Order.
Qed.
Theorem reset_contents_empty q choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false ->
 next_contents q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)=[::].
Proof.
 move=> Reset.
 have NE := MemoryQueueReset.MemoryQueueReset.queue_state_reset view (MemoryQueueControlEdge.MemoryQueueControlEdge.enq_lane q) Reset.
 have ResetD : is_zero (Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reset (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false by destruct q.
 have ResetF : is_zero (Store.acc (MemoryQueueStateBindings.MemoryQueueStateBindings.reset (MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))=false by destruct q.
 have ND := MemoryQueueReset.MemoryQueueReset.queue_state_reset view (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_lane q) ResetD.
 have NF := MemoryQueueReset.MemoryQueueReset.queue_state_reset view (MemoryQueueControlEdge.MemoryQueueControlEdge.full_lane q) ResetF.
 unfold next_contents. rewrite NE ND NF. reflexivity.
Qed.
(* Every event stores its actual edge evaluation and actual root snapshot;
   it cannot be supplied as an arbitrary ghost trace. *)
Inductive actual_events q choices : nat -> seq firrtl.LoCircuit.LoCircuit.sample -> firrtl.LoCircuit.LoCircuit.circuit_state -> firrtl.LoCircuit.LoCircuit.circuit_state -> seq event -> Prop :=
 | events_nil index state : actual_events q choices index [::] state state [::]
 | events_cons index input inputs previous next final state events :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) 1 [::lo_module_0] (0%num) [::] previous input false=Some next ->
 firrtl.LoCircuit.LoCircuit.state_at [::] next=Some state ->
 actual_events q choices index.+1 inputs next final events ->
 actual_events q choices index (input::inputs) previous final (event_of q state::events).
Theorem execute_samples_history q choices samples : forall index previous final p0 older i0
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous),
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index [::lo_module_0] (0%num) samples previous=Some final ->
 exists state events, firrtl.LoCircuit.LoCircuit.state_at [::] final=Some state /\
 actual_events q choices index samples previous final events /\
 next_contents q state=fold_events events (next_contents q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)).
Proof.
 elim: samples=>[|input samples IH] index previous final p0 older i0 before Run.
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Run. inversion Run; subst final.
   exists (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before),[::]. split; first exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root before).
   split; [constructor|reflexivity].
 - cbn [firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples] in Run.
   case Edge: (firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) 1 [::lo_module_0] (0%num) [::] previous input false) => [next|] in Run; last discriminate.
   have [after _] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.successful_edge_view choices (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) previous input next Edge.
   have [state [events [Root [Trace Fold]]]] := IH index.+1 next final (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) previous input after Run.
   have Step := successful_state_step q choices p0 (firrtl.LoFormalExpr.LoFormalExpr.Cycle index) older i0 previous input next before after Edge.
   exists state,(event_of q (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)::events). split; first exact Root.
   split.
   + econstructor; [exact Edge|exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root after)|exact Trace].
   + cbn [fold_events foldl]. rewrite Fold Step. reflexivity.
Qed.
Theorem execute_from_reset_history q choices samples index previous final p0 older i0
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 previous) :
 is_zero (Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.reset_wire q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state before)))=false ->
 firrtl.LoFormalCircuit.LoFormalCircuit.execute_samples choices index [::lo_module_0] (0%num) samples previous=Some final ->
 exists state events, firrtl.LoCircuit.LoCircuit.state_at [::] final=Some state /\
 actual_events q choices index samples previous final events /\
 next_contents q state=fold_events events [::].
Proof.
 move=> Reset Run.
 have [state [events [Root [Trace Fold]]]] := execute_samples_history q choices samples index previous final p0 older i0 before Run.
 exists state,events. split; first exact Root. split; first exact Trace.
 rewrite (reset_contents_empty q choices p0 older i0 previous before Reset) in Fold. exact Fold.
Qed.
Print Assumptions successful_state_step.
Print Assumptions execute_samples_history.
Print Assumptions execute_from_reset_history.
End MemoryQueueHistory.
