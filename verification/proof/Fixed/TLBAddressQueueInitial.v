From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalSnapshots.
From NutFixed Require Import FixedNutCoreModel UpdatedStatic MemoryDataQueueMemory TLBAddressQueueMemory.
Module TLBAddressQueueInitial.
Import TLBAddressQueueMemory.TLBAddressQueueMemory.
Definition memory_insert (mm:LoFirrtl.mapmem) (st:LoCircuit.LoCircuit.stmt) :=
 match st with Smem mem => TE.add (mid mem) (fun _=>LoCircuit.LoCircuit.zeros_of (data_type mem)) mm | _=>mm end.
Lemma filter_memory_fold ss : forall mm,
 List.fold_left memory_insert ss mm = List.fold_left memory_insert
 (filter MemoryDataQueueMemory.MemoryDataQueueMemory.memory_statement ss) mm.
Proof.
 elim: ss => [|st rest IH] mm; first reflexivity.
 destruct st; cbn [List.fold_left filter MemoryDataQueueMemory.MemoryDataQueueMemory.memory_statement memory_insert]; apply IH.
Qed.
Lemma initial_memories_filter ss : LoCircuit.LoCircuit.initial_memories ss =
 LoCircuit.LoCircuit.initial_memories (filter MemoryDataQueueMemory.MemoryDataQueueMemory.memory_statement ss).
Proof. unfold LoCircuit.LoCircuit.initial_memories. exact (filter_memory_fold ss (TE.empty _)). Qed.
Local Opaque lo_module_0_stmts.
Lemma actual_initial_value l address :
 LoCircuit.LoCircuit.get_memory (mid (memory l)) (LoCircuit.LoCircuit.initial_memories lo_module_0_stmts) address = zeros 64.
Proof.
 rewrite initial_memories_filter MemoryDataQueueMemory.MemoryDataQueueMemory.all_actual_memories.
 destruct l; vm_compute; reflexivity.
Qed.
Theorem successful_initial_memories choices phase fuel modules identifier path previous sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase fuel modules identifier path previous sample true=Some states ->
 exists state ports statements,
 LoCircuit.LoCircuit.state_at path states=Some state /\
 LoCircuit.LoCircuit.find_module identifier modules=Some(@FInmod VarOrder.T identifier ports statements) /\
 LoCircuit.LoCircuit.next_memories state=LoCircuit.LoCircuit.initial_memories statements.
Proof.
 destruct fuel as[|fuel];first discriminate.
 cbn[LoFormalCircuit.LoFormalCircuit.eval_module]. intro Run.
 repeat match type of Run with
 | context[match ?test with _ => _ end] =>
   let Branch:=fresh "Branch" in destruct test eqn:Branch;cbn in Run;try discriminate end.
 all:inversion Run;subst.
 all:match goal with
 | Lookup:LoCircuit.LoCircuit.find_module ?id ?ms=Some(@FInmod _ ?actual ?ps ?ss) |- _ =>
   have Identifier:actual=id by(eapply LoFormalSnapshots.LoFormalSnapshots.find_module_actual_identifier;exact Lookup)
 end.
 all:eexists;do 2 eexists;split;[cbn;rewrite eqseqE eqxx;reflexivity|].
 all:split;first(rewrite Identifier;reflexivity).
 all:reflexivity.
Qed.

Theorem generated_initial_memory choices phase previous sample states :
 LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1 [::lo_module_0] 0%num [::] previous sample true = Some states ->
 exists state, LoCircuit.LoCircuit.state_at [::] states = Some state /\
 forall l address, LoCircuit.LoCircuit.get_memory (mid (memory l)) (LoCircuit.LoCircuit.next_memories state) address = zeros 64.
Proof.
 move=> Run.
 have [state [ports [statements [Root [Lookup Memories]]]]] :=
 successful_initial_memories choices phase 1 [::lo_module_0] 0%num [::] previous sample states Run.
 have Top:LoCircuit.LoCircuit.find_module 0%num [::lo_module_0]=Some(@FInmod VarOrder.T 0%num lo_module_0_ports lo_module_0_stmts) by reflexivity.
 rewrite Top in Lookup. injection Lookup as Ports Statements. subst ports statements.
 exists state. split; first exact Root.
 rewrite Memories. exact actual_initial_value.
Qed.
End TLBAddressQueueInitial.
Print Assumptions TLBAddressQueueInitial.generated_initial_memory.
