From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import LoInputKeys LoMemoryEdgeSnapshot MemoryEdgeProjection.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic MemoryDataQueueMemory.
Module TLBAddressQueueMemory.
Inductive level := Level2 | Level1 | Level0.
Definition position l : nat := match l with
 | Level2 => 91645
 | Level1 => 91561
 | Level0 => 91477
 end.
Definition memory l : fmem VarOrder.T := match l with
 | Level2 => (@mk_fmem VarOrder.T (10782%num) (Fuint 64) 1 [:: (@mk_freader_port VarOrder.T (10744%num) (10766%num) (10743%num) (10742%num))] [:: (@mk_fwriter_port VarOrder.T (10741%num) (10738%num) (10740%num) (10739%num) (10736%num))] 0 1 undefined)
 | Level1 => (@mk_fmem VarOrder.T (10853%num) (Fuint 64) 1 [:: (@mk_freader_port VarOrder.T (10815%num) (10837%num) (10814%num) (10813%num))] [:: (@mk_fwriter_port VarOrder.T (10812%num) (10809%num) (10811%num) (10810%num) (10807%num))] 0 1 undefined)
 | Level0 => (@mk_fmem VarOrder.T (10924%num) (Fuint 64) 1 [:: (@mk_freader_port VarOrder.T (10886%num) (10908%num) (10885%num) (10884%num))] [:: (@mk_fwriter_port VarOrder.T (10883%num) (10880%num) (10882%num) (10881%num) (10878%num))] 0 1 undefined)
 end.
Definition write_port l : fwriter_port VarOrder.T := match l with
 | Level2 => (@mk_fwriter_port VarOrder.T (10741%num) (10738%num) (10740%num) (10739%num) (10736%num))
 | Level1 => (@mk_fwriter_port VarOrder.T (10812%num) (10809%num) (10811%num) (10810%num) (10807%num))
 | Level0 => (@mk_fwriter_port VarOrder.T (10883%num) (10880%num) (10882%num) (10881%num) (10878%num))
 end.
Definition read_port l : freader_port VarOrder.T := match l with
 | Level2 => (@mk_freader_port VarOrder.T (10744%num) (10766%num) (10743%num) (10742%num))
 | Level1 => (@mk_freader_port VarOrder.T (10815%num) (10837%num) (10814%num) (10813%num))
 | Level0 => (@mk_freader_port VarOrder.T (10886%num) (10908%num) (10885%num) (10884%num))
 end.
Definition ram l : VarOrder.T := match l with
 | Level2 => 10766%num
 | Level1 => 10837%num
 | Level0 => 10908%num
 end.
Lemma actual_nth l : nth (@Sskip VarOrder.T) lo_module_0_stmts (position l) = @Smem VarOrder.T (memory l).
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma actual_bound l : position l < size lo_module_0_stmts.
Proof. destruct l; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma actual_member l : List.In (@Smem VarOrder.T (memory l)) lo_module_0_stmts.
Proof. rewrite <-actual_nth. exact (nth_list_member _ _ _ _ (actual_bound l)). Qed.
Lemma memory_pending l : List.In (@Smem VarOrder.T (memory l)) nut_pending.
Proof. unfold nut_pending, LoCircuit.LoCircuit.pending. apply List.filter_In. split.
 - exact (actual_member l).
 - reflexivity.
Qed.
Lemma single_writer l : writer (memory l) = [::write_port l].
Proof. destruct l; reflexivity. Qed.
Lemma single_reader l : reader (memory l) = [::read_port l].
Proof. destruct l; reflexivity. Qed.
Lemma output l : data (read_port l) = ram l.
Proof. destruct l; reflexivity. Qed.
Lemma dtype l : data_type (memory l) = Fuint 64.
Proof. destruct l; reflexivity. Qed.
Lemma latency l : read_latency (memory l) = 0.
Proof. destruct l; reflexivity. Qed.
Theorem actual_writer_contents l store before after :
 LoCircuit.LoCircuit.writes (writer (memory l)) (memory l) store before [::] = Some after ->
 forall address, after address =
 if (Store.acc (en0 (write_port l)) store == [::false]) ||
    (Store.acc (mask (write_port l)) store == [::false]) then before address
 else if address == Store.acc (addr0 (write_port l)) store
      then LoCircuit.LoCircuit.fit (data_type (memory l)) (Store.acc (data0 (write_port l)) store)
      else before address.
Proof.
 rewrite single_writer. exact (LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.single_writer_contents
 (write_port l) (memory l) store before after [::]).
Qed.
Local Notation memory_statements := MemoryDataQueueMemory.MemoryDataQueueMemory.memory_statements.
Local Notation memory_statement := MemoryDataQueueMemory.MemoryDataQueueMemory.memory_statement.
Definition table_position l : nat := match l with
 | Level2 => 12
 | Level1 => 9
 | Level0 => 6
 end.
Definition prefix l := take (table_position l) memory_statements.
Definition suffix l := drop (table_position l).+1 memory_statements.
Lemma table_split l : memory_statements = prefix l ++ @Smem VarOrder.T (memory l) :: suffix l.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma before_frame l : all (MemoryEdgeProjection.MemoryEdgeProjection.outside (mid (memory l))) (prefix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Lemma after_frame l : all (MemoryEdgeProjection.MemoryEdgeProjection.outside (mid (memory l))) (suffix l) = true.
Proof. destruct l; vm_compute; reflexivity. Qed.
Local Opaque LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env.
Theorem actual_edge_writes l known store memories reads final final_reads :
 LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known store memories reads = Some (final,final_reads) ->
 LoCircuit.LoCircuit.writes (writer (memory l)) (memory l) store
 (LoCircuit.LoCircuit.get_memory (mid (memory l)) memories) [::] =
 Some (LoCircuit.LoCircuit.get_memory (mid (memory l)) final).
Proof.
 move=> Run. rewrite MemoryEdgeProjection.MemoryEdgeProjection.edge_memories_filter in Run.
 change (LoCircuit.LoCircuit.edge_memories (filter memory_statement lo_module_0_stmts)
 known store memories reads = Some (final,final_reads)) in Run.
 rewrite MemoryDataQueueMemory.MemoryDataQueueMemory.all_actual_memories (table_split l) in Run.
 exact (MemoryEdgeProjection.MemoryEdgeProjection.selected_memory_write (prefix l) (suffix l)
 (memory l) known store memories reads final final_reads (before_frame l) (after_frame l) Run).
Qed.
Theorem successful_queue_memory_write l choices phase previous inputs states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::]
 previous inputs false = Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 LoCircuit.LoCircuit.writes (writer (memory l)) (memory l) (LoCircuit.LoCircuit.current_values state)
 (LoCircuit.LoCircuit.get_memory (mid (memory l))
 (match LoCircuit.LoCircuit.state_at [::] previous with Some prev=>LoCircuit.LoCircuit.next_memories prev
  |None=>LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)) [::] =
 Some (LoCircuit.LoCircuit.get_memory (mid (memory l)) (LoCircuit.LoCircuit.next_memories state)).
Proof.
 move=> Run.
 have [state [ports [statements [known [Root [Lookup Edge]]]]]] :=
 LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.successful_memory_edge choices phase 1 [::lo_module_0]
 0%num [::] previous inputs states Run.
 have LookupTop : LoCircuit.LoCircuit.find_module 0%num [::lo_module_0] = Some lo_module_0 by reflexivity.
 rewrite LookupTop in Lookup. have Equal := Some_inj Lookup.
 have StmtsEqual := f_equal (fun m:LoCircuit.LoCircuit.modul=>match m with FInmod _ _ ss | FExmod _ _ ss=>ss end) Equal.
 cbn in StmtsEqual. subst statements.
 exists state. split; first exact Root.
 exact (actual_edge_writes l _ _ _ _ _ _ Edge).
Qed.
End TLBAddressQueueMemory.
Print Assumptions TLBAddressQueueMemory.actual_edge_writes.
Print Assumptions TLBAddressQueueMemory.successful_queue_memory_write.
