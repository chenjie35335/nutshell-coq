From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel NutCoreStatic OriginalALUAssertion ActualFlatEdgeView LoInputKeys LoEvalInputs LoSettledMemorySnapshot.
From NutProof Require LoadDataQueueMemory LoadDataQueueDriverView MemoryQueueAcceptedWrite.
Module LoadDataQueueReaderView.
Module M:=LoadDataQueueMemory.LoadDataQueueMemory.
Module D:=LoadDataQueueDriverView.LoadDataQueueDriverView.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Local Transparent C.pending.
Lemma memory_pending:List.In(@Smem VarOrder.T M.memory)(C.pending lo_module_0_stmts).
Proof. unfold C.pending. apply List.filter_In. split;first exact M.actual_member. reflexivity. Qed.
Local Opaque C.pending.
Theorem actual_reader_oldmemory choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states):
 R.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 Store.acc 9344%num(L.lane_store view)=
 C.get_memory(mid M.memory)(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)
 (Store.acc 9331%num(L.lane_store view)).
Proof.
 move=>Run.
 have Valid:C.valid_sample lo_module_0_ports inputs=true.
 { eapply successful_eval_valid_sample;[exact nutcore_top_lookup|exact Run]. }
 have Disjoint:=targets_disjoint_valid_sample _ _ _ _ nutcore_port_identifiers_unique Valid nut_pending_targets_disjoint_initial_known.
 have[executed History]:=LoFormalNodeEquations.LoFormalNodeEquations.successful_settle_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(V.view_settle view).
 eapply LoSettledMemorySnapshot.LoSettledMemorySnapshot.history_async_single_reader
 with (mem:=M.memory)(port:=M.reader_port)(memories:=MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous).
 - exact History.
 - exact nut_pending_targets_nodup.
 - exact Disjoint.
 - exact memory_pending.
 - exact M.single_reader.
 - exact M.asynchronous.
 - exact(D.reader_enabled view).
Qed.
Theorem actual_output_oldmemory choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states):
 R.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 Store.acc 9132%num(L.lane_store view)=C.fit(Fuint 64)
 (C.get_memory(mid M.memory)(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)
 (C.fit(Fuint 1)(Store.acc 9307%num(L.lane_store view)))).
Proof. move=>Run. by rewrite(D.output_alias view)(actual_reader_oldmemory choices phase previous inputs states view Run)(D.reader_address view). Qed.
End LoadDataQueueReaderView.
