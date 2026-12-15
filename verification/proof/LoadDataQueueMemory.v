From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic LoInputKeys OriginalX0Assertion.
From NutProof Require MemoryQueueMemoryEdge MemoryEdgeProjection LoMemoryEdgeSnapshot.
Module LoadDataQueueMemory.



Definition reader_port:=@mk_freader_port VarOrder.T 9331%num 9344%num 9330%num 9329%num.
Definition writer_port:=@mk_fwriter_port VarOrder.T 9328%num 9325%num 9327%num 9326%num 9323%num.
Definition memory:=@mk_fmem VarOrder.T 9371%num(Fuint 64)2[::reader_port][::writer_port]0 1 undefined.
Lemma actual_nth:nth(@Sskip VarOrder.T)lo_module_0_stmts 55039=@Smem VarOrder.T memory.
Proof. vm_compute;reflexivity. Qed.
Lemma actual_bound:55039<size lo_module_0_stmts.
Proof. vm_compute;reflexivity. Qed.
Lemma actual_member:List.In(@Smem VarOrder.T memory)lo_module_0_stmts.
Proof. rewrite -actual_nth. exact(nth_list_member _ (@Sskip VarOrder.T)lo_module_0_stmts 55039 actual_bound). Qed.
Lemma single_reader:reader memory=[::reader_port].
Proof. reflexivity. Qed.
Lemma asynchronous:read_latency memory=0.
Proof. reflexivity. Qed.
Lemma single_writer:writer memory=[::writer_port].
Proof. reflexivity. Qed.
Lemma writer_contents store before after:
 firrtl.LoCircuit.LoCircuit.writes(writer memory)memory store before[::]=Some after ->forall address,after address=
 if(Store.acc(en0 writer_port)store==[::false])||(Store.acc(mask writer_port)store==[::false])then before address
 else if address==Store.acc(addr0 writer_port)store then firrtl.LoCircuit.LoCircuit.fit(data_type memory)(Store.acc(data0 writer_port)store)else before address.
Proof. rewrite single_writer. exact(LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.single_writer_contents writer_port memory store before after[::]). Qed.
Definition prefix:=take 10 NutProof.MemoryQueueMemoryEdge.MemoryQueueMemoryEdge.memory_statements.
Definition suffix:=drop 11 NutProof.MemoryQueueMemoryEdge.MemoryQueueMemoryEdge.memory_statements.
Lemma table_split:NutProof.MemoryQueueMemoryEdge.MemoryQueueMemoryEdge.memory_statements=prefix++@Smem VarOrder.T memory::suffix.
Proof. vm_compute;reflexivity. Qed.
Lemma before_frame:all(MemoryEdgeProjection.MemoryEdgeProjection.outside(mid memory))prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma after_frame:all(MemoryEdgeProjection.MemoryEdgeProjection.outside(mid memory))suffix=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
Theorem actual_edge_writes known store memories reads final final_reads:
 firrtl.LoCircuit.LoCircuit.edge_memories lo_module_0_stmts known store memories reads=Some(final,final_reads) ->
 firrtl.LoCircuit.LoCircuit.writes(writer memory)memory store(firrtl.LoCircuit.LoCircuit.get_memory(mid memory)memories)[::]=Some(firrtl.LoCircuit.LoCircuit.get_memory(mid memory)final).
Proof.
 move=>Run. rewrite MemoryEdgeProjection.MemoryEdgeProjection.edge_memories_filter in Run.
 change(firrtl.LoCircuit.LoCircuit.edge_memories(filter NutProof.MemoryQueueMemoryEdge.MemoryQueueMemoryEdge.memory_statement lo_module_0_stmts)known store memories reads=Some(final,final_reads))in Run.
 rewrite NutProof.MemoryQueueMemoryEdge.MemoryQueueMemoryEdge.all_actual_memories table_split in Run.
 exact(MemoryEdgeProjection.MemoryEdgeProjection.selected_memory_write prefix suffix memory known store memories reads final final_reads before_frame after_frame Run).
Qed.
Theorem successful_writer choices phase previous inputs states:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 exists state,firrtl.LoCircuit.LoCircuit.state_at[::]states=Some state /\
 firrtl.LoCircuit.LoCircuit.writes(writer memory)memory(firrtl.LoCircuit.LoCircuit.current_values state)
 (firrtl.LoCircuit.LoCircuit.get_memory(mid memory)(match firrtl.LoCircuit.LoCircuit.state_at[::]previous with Some previous_state=>firrtl.LoCircuit.LoCircuit.next_memories previous_state|None=>firrtl.LoCircuit.LoCircuit.initial_memories lo_module_0_stmts end))[::]=
 Some(firrtl.LoCircuit.LoCircuit.get_memory(mid memory)(firrtl.LoCircuit.LoCircuit.next_memories state)).
Proof.
 move=>Run.
 have[state[ports[statements[known[Root[Lookup Edge]]]]]]:=LoMemoryEdgeSnapshot.LoMemoryEdgeSnapshot.successful_memory_edge choices phase 1[::lo_module_0]0%num[::]previous inputs states Run.
 have Top:firrtl.LoCircuit.LoCircuit.find_module 0%num[::lo_module_0]=Some lo_module_0 by reflexivity.
 rewrite Top in Lookup. have Equal:=Some_inj Lookup.
 have Stmts:=f_equal(fun m:firrtl.LoCircuit.LoCircuit.modul=>match m with FInmod _ _ ss|FExmod _ _ ss=>ss end)Equal.
 cbn in Stmts. subst statements.
 exists state. split;first exact Root. exact(actual_edge_writes _ _ _ _ _ _ Edge).
Qed.
End LoadDataQueueMemory.
