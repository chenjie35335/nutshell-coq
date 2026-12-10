From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView.
From NutProof Require LoadDataQueueMemory LoadDataQueueDriverView MemoryQueueAcceptedWrite ALUWritebackPipelineContracts.
Module LoadDataQueueValueEdge.
Module M:=LoadDataQueueMemory.LoadDataQueueMemory.
Module D:=LoadDataQueueDriverView.LoadDataQueueDriverView.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Definition cell memories:=C.get_memory(mid M.memory)memories.
Theorem actual_accepted_write choices phase previous inputs states
 (view:V.edge_view choices phase previous inputs states)e E:
 R.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 Store.acc 9309%num(L.lane_store view)=[::e] ->Store.acc 9358%num(L.lane_store view)=[::E] ->
 forall address,cell(C.next_memories(V.view_state view))address=
 if E&&(address==[::e])then C.fit(Fuint 64)(Store.acc 1791%num(L.lane_store view))
 else cell(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)address.
Proof.
 move=>Run Ptr Fire address.
 have[state[Root Writes]]:=M.successful_writer choices phase previous inputs states Run.
 rewrite(V.view_root view)in Root. have Equal:=Some_inj Root. subst state.
 have Contents:=M.writer_contents(L.lane_store view)_ _ Writes address.
 have[Enable Active]:=D.enqueue_ports view e E Ptr Fire.
 destruct E.
 - have[Mask[Address Data]]:=Active Logic.eq_refl.
   have Payload:=D.accepted_payload view Fire.
   rewrite Enable Mask Address Data Payload !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Contents.
   exact Contents.
 - rewrite Enable in Contents. exact Contents.
Qed.
End LoadDataQueueValueEdge.
