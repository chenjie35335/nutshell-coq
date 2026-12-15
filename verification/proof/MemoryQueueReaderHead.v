From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView MemoryQueueReaderView
 MemoryQueueControlEdge MemoryQueueAcceptedWrite MemoryQueueContentsEdge MemoryQueueOrder.
Module MemoryQueueReaderHead.



Definition observed q s := map (fun field=>Store.acc
 (data (MemoryQueueReaderView.MemoryQueueReaderView.port field)) s)
 (MemoryQueueContentsEdge.MemoryQueueContentsEdge.fields q).
Lemma field_deq q field : List.In field (MemoryQueueContentsEdge.MemoryQueueContentsEdge.fields q) ->
 MemoryQueueReaderView.MemoryQueueReaderView.deq_reg field=MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q.
Proof. destruct q; cbn [MemoryQueueContentsEdge.MemoryQueueContentsEdge.fields List.In];
 intros Member; repeat destruct Member as [<-|Member]; try contradiction; reflexivity. Qed.
Theorem actual_reader_tuple q choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) d :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false=Some states ->
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::d] ->
 observed q (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 MemoryQueueContentsEdge.MemoryQueueContentsEdge.tuple q
 (MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous) d.
Proof.
 move=> Run Pointer. unfold observed, MemoryQueueContentsEdge.MemoryQueueContentsEdge.tuple.
 apply List.map_ext_in. intros field Member.
 rewrite (MemoryQueueReaderView.MemoryQueueReaderView.actual_reader_oldmemory choices phase previous inputs states view field Run).
 rewrite (MemoryQueueReaderView.MemoryQueueReaderView.reader_address view field) (field_deq q field Member) Pointer.
 destruct d; reflexivity.
Qed.
(* This is the OLD head, including simultaneous enqueue/dequeue cycles. It does
   not assert that a reference memory request guarantees a nonempty DUT queue. *)
Theorem nonempty_actual_head q choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e d f :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false=Some states ->
 Store.acc (MemoryQueueControlEdge.MemoryQueueControlEdge.deq_reg q) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::d] ->
 MemoryQueueOccupancy.MemoryQueueOccupancy.empty e d f=false ->
 exists tail, MemoryQueueOrder.MemoryQueueOrder.contents e d f
 (MemoryQueueContentsEdge.MemoryQueueContentsEdge.tuple q
 (MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous))=
 observed q (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))::tail.
Proof.
 move=> Run Pointer Nonempty.
 rewrite (actual_reader_tuple q choices phase previous inputs states view d Run Pointer).
 exact (MemoryQueueOrder.MemoryQueueOrder.nonempty_head e d f _ Nonempty).
Qed.
Print Assumptions actual_reader_tuple.
Print Assumptions nonempty_actual_head.
End MemoryQueueReaderHead.
