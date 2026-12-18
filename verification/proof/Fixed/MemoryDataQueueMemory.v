From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoInputKeys LoMemoryEdgeSnapshot MemoryEdgeProjection.
From NutFixed Require Import UpdatedStatic MemoryDataBypass.
Module MemoryDataQueueMemory.
Import MemoryDataBypass.MemoryDataBypass.

(* Depth one. The old two-slot pointers are gone. The asynchronous
   reader and synchronous writer both address a single zero key. *)
Inductive field := StoreWidth | StoreAddress | LoadWidth | LoadAddress.
Definition link f := match f with StoreWidth=>sw | StoreAddress=>sa | LoadWidth=>lw | LoadAddress=>la end.
Definition position (f:field) : nat := match f with
 | StoreWidth => 91395
 | StoreAddress => 91393
 | LoadWidth => 91311
 | LoadAddress => 91309
 end.
Definition memory (f:field) : fmem VarOrder.T := match f with
 | StoreWidth => (@mk_fmem VarOrder.T (10992%num) (Fuint 7) 1 [:: (@mk_freader_port VarOrder.T (10939%num) (10975%num) (10938%num) (10937%num))] [:: (@mk_fwriter_port VarOrder.T (10936%num) (10930%num) (10934%num) (10932%num) (10928%num))] 0 1 undefined)
 | StoreAddress => (@mk_fmem VarOrder.T (10994%num) (Fuint 64) 1 [:: (@mk_freader_port VarOrder.T (10957%num) (10978%num) (10956%num) (10955%num))] [:: (@mk_fwriter_port VarOrder.T (10954%num) (10951%num) (10953%num) (10952%num) (10949%num))] 0 1 undefined)
 | LoadWidth => (@mk_fmem VarOrder.T (11062%num) (Fuint 7) 1 [:: (@mk_freader_port VarOrder.T (11009%num) (11045%num) (11008%num) (11007%num))] [:: (@mk_fwriter_port VarOrder.T (11006%num) (11000%num) (11004%num) (11002%num) (10998%num))] 0 1 undefined)
 | LoadAddress => (@mk_fmem VarOrder.T (11064%num) (Fuint 64) 1 [:: (@mk_freader_port VarOrder.T (11027%num) (11048%num) (11026%num) (11025%num))] [:: (@mk_fwriter_port VarOrder.T (11024%num) (11021%num) (11023%num) (11022%num) (11019%num))] 0 1 undefined)
 end.
Definition write_port (f:field) : fwriter_port VarOrder.T := match f with
 | StoreWidth => (@mk_fwriter_port VarOrder.T (10936%num) (10930%num) (10934%num) (10932%num) (10928%num))
 | StoreAddress => (@mk_fwriter_port VarOrder.T (10954%num) (10951%num) (10953%num) (10952%num) (10949%num))
 | LoadWidth => (@mk_fwriter_port VarOrder.T (11006%num) (11000%num) (11004%num) (11002%num) (10998%num))
 | LoadAddress => (@mk_fwriter_port VarOrder.T (11024%num) (11021%num) (11023%num) (11022%num) (11019%num))
 end.
Definition read_port (f:field) : freader_port VarOrder.T := match f with
 | StoreWidth => (@mk_freader_port VarOrder.T (10939%num) (10975%num) (10938%num) (10937%num))
 | StoreAddress => (@mk_freader_port VarOrder.T (10957%num) (10978%num) (10956%num) (10955%num))
 | LoadWidth => (@mk_freader_port VarOrder.T (11009%num) (11045%num) (11008%num) (11007%num))
 | LoadAddress => (@mk_freader_port VarOrder.T (11027%num) (11048%num) (11026%num) (11025%num))
 end.
Lemma actual_nth f : nth (@Sskip VarOrder.T) lo_module_0_stmts (position f) = @Smem VarOrder.T (memory f).
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma actual_bound f : position f < size lo_module_0_stmts.
Proof. destruct f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts.
Lemma actual_member f : List.In (@Smem VarOrder.T (memory f)) lo_module_0_stmts.
Proof. rewrite <-actual_nth. exact (nth_list_member _ _ _ _ (actual_bound f)). Qed.
Lemma single_writer f : writer (memory f) = [::write_port f].
Proof. destruct f; reflexivity. Qed.
(* The keys below are the original bits keys used by LoFirrtl.memupd;
   no integer-address quotient or alternative equality is introduced. *)
Theorem actual_writer_contents f store before after :
 firrtl.LoCircuit.LoCircuit.writes (writer (memory f)) (memory f) store before [::] = Some after ->
 forall address, after address =
 if (Store.acc (en0 (write_port f)) store == [::false]) ||
    (Store.acc (mask (write_port f)) store == [::false]) then before address
 else if address == Store.acc (addr0 (write_port f)) store
      then firrtl.LoCircuit.LoCircuit.fit (data_type (memory f)) (Store.acc (data0 (write_port f)) store)
      else before address.
Proof.
 rewrite single_writer. exact (LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.single_writer_contents
 (write_port f) (memory f) store before after [::]).
Qed.


Lemma single_reader f : reader (memory f) = [::read_port f].
Proof. destruct f; reflexivity. Qed.
Lemma linked f : List.In (link f) channels.
Proof. destruct f; cbn [link channels List.In];tauto. Qed.
Lemma output f : data (read_port f) = ram (link f).
Proof. by destruct f. Qed.
Lemma dtype f : data_type (memory f) = Fuint (size_of (link f)).
Proof. by destruct f. Qed.
Definition memory_statements : seq firrtl.LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_91309;lo_module_0_stmt_91310;lo_module_0_stmt_91311;lo_module_0_stmt_91393;lo_module_0_stmt_91394;lo_module_0_stmt_91395;lo_module_0_stmt_91477;lo_module_0_stmt_91478;lo_module_0_stmt_91479;lo_module_0_stmt_91561;lo_module_0_stmt_91562;lo_module_0_stmt_91563;lo_module_0_stmt_91645;lo_module_0_stmt_91646;lo_module_0_stmt_91647].
Definition memory_statement (st : firrtl.LoCircuit.LoCircuit.stmt) := match st with Smem _ => true | _ => false end.
Lemma all_actual_memories : filter memory_statement lo_module_0_stmts = memory_statements.
Proof. vm_compute. reflexivity. Qed.
Definition table_position (f:field) : nat := match f with
 | StoreWidth => 5
 | StoreAddress => 3
 | LoadWidth => 2
 | LoadAddress => 0
 end.
Definition prefix f := take (table_position f) memory_statements.
Definition suffix f := drop (table_position f).+1 memory_statements.
Lemma table_split f : memory_statements =
 prefix f ++ @Smem VarOrder.T (memory f) :: suffix f.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma before_frame f : all (MemoryEdgeProjection.MemoryEdgeProjection.outside
 (mid (memory f))) (prefix f) = true.
Proof. destruct f; vm_compute; reflexivity. Qed.
Lemma after_frame f : all (MemoryEdgeProjection.MemoryEdgeProjection.outside
 (mid (memory f))) (suffix f) = true.
Proof. destruct f; vm_compute; reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem actual_edge_writes f known store memories reads final final_reads :
 firrtl.LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known store memories reads = Some (final,final_reads) ->
 firrtl.LoCircuit.LoCircuit.writes (writer (memory f))
 (memory f) store
 (firrtl.LoCircuit.LoCircuit.get_memory (mid (memory f)) memories) [::] =
 Some (firrtl.LoCircuit.LoCircuit.get_memory (mid (memory f)) final).
Proof.
 move=> Run. rewrite MemoryEdgeProjection.MemoryEdgeProjection.edge_memories_filter in Run.
 change (firrtl.LoCircuit.LoCircuit.edge_memories (filter memory_statement lo_module_0_stmts)
 known store memories reads = Some (final,final_reads)) in Run.
 rewrite all_actual_memories (table_split f) in Run.
 exact (MemoryEdgeProjection.MemoryEdgeProjection.selected_memory_write (prefix f) (suffix f)
 (memory f) known store memories reads final final_reads
 (before_frame f) (after_frame f) Run).
Qed.
Theorem successful_queue_memory_write f choices phase previous inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 firrtl.LoCircuit.LoCircuit.writes (writer (memory f))
 (memory f) (firrtl.LoCircuit.LoCircuit.current_values state)
 (firrtl.LoCircuit.LoCircuit.get_memory (mid (memory f))
 (match firrtl.LoCircuit.LoCircuit.state_at [::] previous with Some prev=>firrtl.LoCircuit.LoCircuit.next_memories prev | None=>firrtl.LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end)) [::] =
 Some (firrtl.LoCircuit.LoCircuit.get_memory (mid (memory f)) (firrtl.LoCircuit.LoCircuit.next_memories state)).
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
End MemoryDataQueueMemory.
