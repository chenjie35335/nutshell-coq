From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane MemoryQueueOutputBindings ALUWritebackPipelineContracts.
Module MemoryQueueOutputView.



Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma output_reference {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) MemoryQueueOutputBindings.MemoryQueueOutputBindings.statements ->
 List.In (sink,Fuint width) MemoryQueueOutputBindings.MemoryQueueOutputBindings.wires ->
 Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Typed. apply (NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width).
 - exact (MemoryQueueOutputBindings.MemoryQueueOutputBindings.member_pending _ Member).
 - exact (MemoryQueueOutputBindings.MemoryQueueOutputBindings.wire_type choices phase previous inputs states view _ _ Typed).
Qed.
Ltac output_ref := apply output_reference;
 [cbn [MemoryQueueOutputBindings.MemoryQueueOutputBindings.statements List.In];tauto|
 cbn [MemoryQueueOutputBindings.MemoryQueueOutputBindings.wires List.In];tauto].
(* Unconditional wiring identities. Reader contents and FIFO token alignment
   with the reference request remain separate history obligations. *)
Theorem store_width_from_memory_reader {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9120%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9260%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First : Store.acc (9120%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9214%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 have Second : Store.acc (9214%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9260%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 by rewrite First Second ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions store_width_from_memory_reader.
Theorem store_data_from_memory_reader {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9124%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9261%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First : Store.acc (9124%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9215%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 have Second : Store.acc (9215%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9261%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 by rewrite First Second ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions store_data_from_memory_reader.
Theorem store_addr_from_memory_reader {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9128%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9262%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First : Store.acc (9128%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9216%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 have Second : Store.acc (9216%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9262%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 by rewrite First Second ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions store_addr_from_memory_reader.
Theorem load_width_from_memory_reader {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9136%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9343%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First : Store.acc (9136%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 have Second : Store.acc (9297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9343%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 by rewrite First Second ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions load_width_from_memory_reader.
Theorem load_addr_from_memory_reader {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (9140%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9345%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 have First : Store.acc (9140%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9299%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 have Second : Store.acc (9299%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9345%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) by output_ref.
 by rewrite First Second ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions load_addr_from_memory_reader.
End MemoryQueueOutputView.
