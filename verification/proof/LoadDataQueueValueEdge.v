From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView.
From NutProof Require LoadDataQueueMemory LoadDataQueueDriverView MemoryQueueAcceptedWrite ALUWritebackPipelineContracts.
Module LoadDataQueueValueEdge.






Definition cell memories:=firrtl.LoCircuit.LoCircuit.get_memory(mid NutProof.LoadDataQueueMemory.LoadDataQueueMemory.memory)memories.
Theorem actual_accepted_write choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states)e E:
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices phase 1[::lo_module_0]0%num[::]previous inputs false=Some states ->
 Store.acc 9309%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::e] ->Store.acc 9358%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=[::E] ->
 forall address,cell(firrtl.LoCircuit.LoCircuit.next_memories(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))address=
 if E&&(address==[::e])then firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 1791%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))
 else cell(MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.old_memories previous)address.
Proof.
 move=>Run Ptr Fire address.
 have[state[Root Writes]]:=NutProof.LoadDataQueueMemory.LoadDataQueueMemory.successful_writer choices phase previous inputs states Run.
 rewrite(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_root view)in Root. have Equal:=Some_inj Root. subst state.
 have Contents:=NutProof.LoadDataQueueMemory.LoadDataQueueMemory.writer_contents(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)_ _ Writes address.
 have[Enable Active]:=NutProof.LoadDataQueueDriverView.LoadDataQueueDriverView.enqueue_ports view e E Ptr Fire.
 destruct E.
 - have[Mask[Address Data]]:=Active Logic.eq_refl.
   have Payload:=NutProof.LoadDataQueueDriverView.LoadDataQueueDriverView.accepted_payload view Fire.
   rewrite Enable Mask Address Data Payload !ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Contents.
   exact Contents.
 - rewrite Enable in Contents. exact Contents.
Qed.
End LoadDataQueueValueEdge.
