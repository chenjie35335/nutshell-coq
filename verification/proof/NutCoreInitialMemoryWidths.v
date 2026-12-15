From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreMemoryReadTransport KnownStoreWidths X0ConnectionEquations.
Module NutCoreInitialMemoryWidths.





Definition memory_insert (mm : LoFirrtl.mapmem) (st : firrtl.LoCircuit.LoCircuit.stmt) :=
 match st with Smem mem => TE.add (mid mem) (fun _ => firrtl.LoCircuit.LoCircuit.zeros_of (data_type mem)) mm | _ => mm end.
Lemma filter_memory_fold ss : forall mm,
 List.fold_left memory_insert ss mm = List.fold_left memory_insert (filter NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statement ss) mm.
Proof.
 elim: ss => [|st rest IH] mm; first reflexivity.
 destruct st; cbn [List.fold_left filter NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statement memory_insert]; apply IH.
Qed.
Lemma initial_memories_filter ss : firrtl.LoCircuit.LoCircuit.initial_memories ss = firrtl.LoCircuit.LoCircuit.initial_memories (filter NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statement ss).
Proof. unfold firrtl.LoCircuit.LoCircuit.initial_memories. exact (filter_memory_fold ss (TE.empty _)). Qed.
Definition compact_initial_memories := firrtl.LoCircuit.LoCircuit.initial_memories NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Local Opaque firrtl.LoCircuit.LoCircuit.initial_memories NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Lemma actual_initial_memories_compact : firrtl.LoCircuit.LoCircuit.initial_memories lo_module_0_stmts = compact_initial_memories.
Proof. rewrite initial_memories_filter NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.all_actual_memories. reflexivity. Qed.

Local Transparent firrtl.LoCircuit.LoCircuit.initial_memories NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Lemma compact_lookup_zero mem : List.In (@Smem VarOrder.T mem) NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 firrtl.LoCircuit.LoCircuit.get_memory (mid mem) compact_initial_memories = (fun _ => firrtl.LoCircuit.LoCircuit.zeros_of (data_type mem)).
Proof.
 intro Member. cbn [NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements List.In] in Member.
 repeat match type of Member with _ \/ _ => destruct Member as [Member|Member] end; try contradiction;
 injection Member as Same; subst mem; vm_compute; reflexivity.
Qed.

Definition sink_types_ok (te : TE.env) (st : firrtl.LoCircuit.LoCircuit.stmt) := match st with
 | Smem mem => all (fun port => TE.vtyp (data port) te == data_type mem) (reader mem)
 | _ => false end.
Lemma read_sink_type_certificate :
 let te := firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts in all (sink_types_ok te) NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements = true.
Proof. vm_compute. reflexivity. Qed.
Definition sink_frames_ok (st : firrtl.LoCircuit.LoCircuit.stmt) := match st with
 | Smem mem => all (fun port => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside (data port)) lo_module_0_stmts) (reader mem)
 | _ => false end.
Lemma read_sink_frame_certificate : all sink_frames_ok NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.initial_memories firrtl.LoCircuit.LoCircuit.type_env NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements.
Theorem actual_initial_memory_word_width mem address :
 List.In (@Smem VarOrder.T mem) NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements ->
 size (firrtl.LoCircuit.LoCircuit.get_memory (mid mem) (firrtl.LoCircuit.LoCircuit.initial_memories lo_module_0_stmts) address) = sizeof_fgtyp (data_type mem).
Proof.
 intro Member. rewrite actual_initial_memories_compact (compact_lookup_zero mem Member).
 exact (NutProof.KnownStoreWidths.KnownStoreWidths.zero_memory_width (data_type mem) address).
Qed.
Theorem actual_read_sink_initial_type mem port :
 List.In (@Smem VarOrder.T mem) NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements -> List.In port (reader mem) ->
 TE.vtyp (data port) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) = data_type mem.
Proof.
 intros Member Port.
 have Memory := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ read_sink_type_certificate Member.
 change (all (fun p => TE.vtyp (data p) (firrtl.LoCircuit.LoCircuit.type_env lo_module_0_ports lo_module_0_stmts) == data_type mem) (reader mem) = true) in Memory.
 exact (elimT eqP (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Memory Port)).
Qed.
Theorem actual_read_sink_type_frame mem port :
 List.In (@Smem VarOrder.T mem) NutProof.NutCoreMemoryReadTransport.NutCoreMemoryReadTransport.memory_statements -> List.In port (reader mem) ->
 all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside (data port)) lo_module_0_stmts = true.
Proof.
 intros Member Port.
 have Memory := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ read_sink_frame_certificate Member.
 change (all (fun p => all (NutProof.X0ConnectionEquations.X0ConnectionEquations.type_node_outside (data p)) lo_module_0_stmts) (reader mem) = true) in Memory.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Memory Port).
Qed.
Print Assumptions actual_initial_memory_word_width.
Print Assumptions actual_read_sink_initial_type.
Print Assumptions actual_read_sink_type_frame.
End NutCoreInitialMemoryWidths.
