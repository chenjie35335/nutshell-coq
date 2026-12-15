From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalALUAssertion ActualFlatEdgeView LoInputKeys LoEvalInputs LoSettledMemorySnapshot.
From NutProof Require LoadDataQueueMemory LoadDataQueueDriverView MemoryQueueAcceptedWrite.
Module LoadDataQueueReaderView.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Local Transparent firrtl.LoCircuit.LoCircuit.pending.
Lemma memory_pending:List.In(@Smem VarOrder.T NutProof.LoadDataQueueMemory.LoadDataQueueMemory.memory)(firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof. unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split;first exact NutProof.LoadDataQueueMemory.LoadDataQueueMemory.actual_member. reflexivity. Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Theorem actual_reader_oldmemory choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 Store.acc 9344%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=
 firrtl.LoCircuit.LoCircuit.get_memory(mid NutProof.LoadDataQueueMemory.LoadDataQueueMemory.memory)(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)
 (Store.acc 9331%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=>Run.
 have Valid:firrtl.LoCircuit.LoCircuit.valid_sample lo_module_0_ports inputs=true.
 { eapply successful_eval_valid_sample;[exact nutcore_top_lookup|exact Run]. }
 have Disjoint:=targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have[executed History]:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_settle view).
 eapply LoSettledMemorySnapshot.LoSettledMemorySnapshot.history_async_single_reader
 with (mem:=NutProof.LoadDataQueueMemory.LoadDataQueueMemory.memory)(port:=NutProof.LoadDataQueueMemory.LoadDataQueueMemory.reader_port)(memories:=MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous).
 - exact History.
 - exact nut_pending_targets_nodup.
 - exact Disjoint.
 - exact memory_pending.
 - exact NutProof.LoadDataQueueMemory.LoadDataQueueMemory.single_reader.
 - exact NutProof.LoadDataQueueMemory.LoadDataQueueMemory.asynchronous.
 - exact(NutProof.LoadDataQueueDriverView.LoadDataQueueDriverView.reader_enabled view).
Qed.
Theorem actual_output_oldmemory choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 Store.acc 9132%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)
 (firrtl.LoCircuit.LoCircuit.get_memory(mid NutProof.LoadDataQueueMemory.LoadDataQueueMemory.memory)(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)
 (firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(Store.acc 9307%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)))).
Proof. move=>Run. by rewrite(NutProof.LoadDataQueueDriverView.LoadDataQueueDriverView.output_alias view)(actual_reader_oldmemory choices phase previous inputs states view Run)(NutProof.LoadDataQueueDriverView.LoadDataQueueDriverView.reader_address view). Qed.
End LoadDataQueueReaderView.
