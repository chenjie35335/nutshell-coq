From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys MemoryQueueWriterBindings MemoryEdgeProjection LoMemoryEdgeSnapshot.
Module MemoryQueueMemoryEdge.


Definition memory_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_54705;lo_module_0_stmt_54706;lo_module_0_stmt_54707;lo_module_0_stmt_54816;lo_module_0_stmt_54817;lo_module_0_stmt_54818;lo_module_0_stmt_54927;lo_module_0_stmt_54928;lo_module_0_stmt_54929;lo_module_0_stmt_55038;lo_module_0_stmt_55039;lo_module_0_stmt_55040;lo_module_0_stmt_55149;lo_module_0_stmt_55150;lo_module_0_stmt_55151].
Definition memory_statement (st : firrtl.LoCircuit.LoCircuit.stmt) := match st with Smem _ => true | _ => false end.
Lemma all_actual_memories : filter memory_statement lo_module_0_stmts = memory_statements.
Proof. vm_compute. reflexivity. Qed.
Definition table_position (f:MemoryQueueWriterBindings.MemoryQueueWriterBindings.field) : nat :=
 match f with
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth => 14
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData => 13
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress => 12
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth => 11
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadAddress => 9 end.
Definition prefix f := take (table_position f) memory_statements.
Definition suffix f := drop (table_position f).+1 memory_statements.
Lemma table_split f : memory_statements =
 prefix f ++ @Smem VarOrder.T (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f) :: suffix f.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma before_frame f : all (MemoryEdgeProjection.MemoryEdgeProjection.outside
 (mid (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))) (prefix f) = true.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma after_frame f : all (MemoryEdgeProjection.MemoryEdgeProjection.outside
 (mid (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))) (suffix f) = true.
Proof. destruct f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem actual_edge_writes f known store memories reads final final_reads :
 firrtl.LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known store memories reads = Some (final,final_reads) ->
 firrtl.LoCircuit.LoCircuit.writes (writer (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))
 (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f) store
 (firrtl.LoCircuit.LoCircuit.get_memory (mid (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)) memories) [::] =
 Some (firrtl.LoCircuit.LoCircuit.get_memory (mid (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)) final).
Proof.
 move=> Run. rewrite MemoryEdgeProjection.MemoryEdgeProjection.edge_memories_filter in Run.
 change (firrtl.LoCircuit.LoCircuit.edge_memories (filter memory_statement lo_module_0_stmts)
 known store memories reads = Some (final,final_reads)) in Run.
 rewrite all_actual_memories (table_split f) in Run.
 exact (MemoryEdgeProjection.MemoryEdgeProjection.selected_memory_write (prefix f) (suffix f)
 (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f) known store memories reads final final_reads
 (before_frame f) (after_frame f) Run).
Qed.
Theorem successful_queue_memory_write f choices phase previous inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 firrtl.LoCircuit.LoCircuit.writes (writer (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))
 (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f) (firrtl.LoCircuit.LoCircuit.current_values state)
 (firrtl.LoCircuit.LoCircuit.get_memory (mid (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f))
 (match firrtl.LoCircuit.LoCircuit.state_at [::] previous with Some prev=>firrtl.LoCircuit.LoCircuit.next_memories prev | None=>firrtl.LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)) [::] =
 Some (firrtl.LoCircuit.LoCircuit.get_memory (mid (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)) (firrtl.LoCircuit.LoCircuit.next_memories state)).
Proof.
 move=> Run.
 have [state [ports [statements [known [Root [Lookup Edge]]]]]] :=
 LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.successful_memory_edge choices phase 1 [::lo_module_0] (0%num) [::] previous inputs states Run.
 have LookupTop : firrtl.LoCircuit.LoCircuit.find_module (0%num) [::lo_module_0] = Some lo_module_0 by reflexivity.
 rewrite LookupTop in Lookup. have Equal := Some_inj Lookup.
 have StmtsEqual := f_equal (fun m:firrtl.LoCircuit.LoCircuit.modul=>match m with FInmod _ _ ss | FExmod _ _ ss=>ss end) Equal.
 cbn in StmtsEqual. subst statements.
 exists state. split; first exact Root.
 exact (actual_edge_writes f _ _ _ _ _ _ Edge).
Qed.
Print Assumptions actual_edge_writes.
Print Assumptions successful_queue_memory_write.
End MemoryQueueMemoryEdge.
