From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView LoInputKeys MemoryQueueWriterBindings MemoryQueueMemoryEdge MemoryQueueEnqueueView ALUWritebackPipelineContracts.
Module MemoryQueueAcceptedWrite.



Definition old_memories previous := match firrtl.LoCircuit.LoCircuit.state_at [::] previous with
 | Some prev=>firrtl.LoCircuit.LoCircuit.next_memories prev | None=>firrtl.LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end.
Definition cell f memories := firrtl.LoCircuit.LoCircuit.get_memory (mid (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)) memories.
Definition payload f store := firrtl.LoCircuit.LoCircuit.fit (data_type (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))
 (Store.acc (MemoryQueueEnqueueView.MemoryQueueEnqueueView.payload f) store).
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env.
Theorem actual_accepted_write f choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e E :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false=Some states ->
 Store.acc (MemoryQueueEnqueueView.MemoryQueueEnqueueView.pointer f) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (MemoryQueueEnqueueView.MemoryQueueEnqueueView.fire f) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] ->
 forall address, cell f (firrtl.LoCircuit.LoCircuit.next_memories (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) address =
 if E && (address == [::e]) then payload f (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))
 else cell f (old_memories previous) address.
Proof.
 move=> Run Ptr Fire address.
 have [state [Root Writes]] := MemoryQueueMemoryEdge.MemoryQueueMemoryEdge.successful_queue_memory_write f choices phase previous inputs states Run.
 rewrite (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view) in Root. have Equal:=Some_inj Root. subst state.
 have Contents := MemoryQueueWriterBindings.MemoryQueueWriterBindings.actual_writer_contents f
 (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) _ _ Writes address.
 have [Enable Active] := MemoryQueueEnqueueView.MemoryQueueEnqueueView.actual_enqueue_ports f choices phase previous inputs states view e E Ptr Fire.
 destruct E.
 - have [Mask [Address Data]] := Active Logic.eq_refl.
   rewrite Enable Mask Address Data in Contents.
   have Fit word : firrtl.LoCircuit.LoCircuit.fit (data_type (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))
    (firrtl.LoCircuit.LoCircuit.fit (data_type (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)) word)=
    firrtl.LoCircuit.LoCircuit.fit (data_type (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)) word.
   { destruct f; apply ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent. }
   rewrite Fit in Contents. exact Contents.
 - rewrite Enable in Contents. exact Contents.
Qed.
Print Assumptions actual_accepted_write.
End MemoryQueueAcceptedWrite.
