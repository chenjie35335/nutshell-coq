From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane DUTMemoryRequestRoutingBindings ALUWritebackPipelineContracts.
Module DUTMemoryRequestRouting.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp.
Lemma output_reference {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) DUTMemoryRequestRoutingBindings.DUTMemoryRequestRoutingBindings.statements ->
 List.In (sink,Fuint width) DUTMemoryRequestRoutingBindings.DUTMemoryRequestRoutingBindings.wires ->
 Store.acc sink (L.lane_store view)=C.fit (Fuint width) (Store.acc source (L.lane_store view)).
Proof.
 move=> Member Typed. apply (L.lane_reference_connection view sink source width).
 - exact (DUTMemoryRequestRoutingBindings.DUTMemoryRequestRoutingBindings.member_pending _ Member).
 - exact (DUTMemoryRequestRoutingBindings.DUTMemoryRequestRoutingBindings.wire_type choices phase previous inputs states view _ _ Typed).
Qed.
Ltac output_ref := apply output_reference;
 [cbn [DUTMemoryRequestRoutingBindings.DUTMemoryRequestRoutingBindings.statements List.In];tauto|
 cbn [DUTMemoryRequestRoutingBindings.DUTMemoryRequestRoutingBindings.wires List.In];tauto].
Theorem request_103_source {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (103%num) (L.lane_store view)=C.fit (Fuint 39) (Store.acc (45254%num) (L.lane_store view)).
Proof.
 have E0 : Store.acc (103%num) (L.lane_store view)=C.fit (Fuint 39) (Store.acc (8173%num) (L.lane_store view)) by output_ref.
 have E1 : Store.acc (8173%num) (L.lane_store view)=C.fit (Fuint 39) (Store.acc (41690%num) (L.lane_store view)) by output_ref.
 have E2 : Store.acc (41690%num) (L.lane_store view)=C.fit (Fuint 39) (Store.acc (44980%num) (L.lane_store view)) by output_ref.
 have E3 : Store.acc (44980%num) (L.lane_store view)=C.fit (Fuint 39) (Store.acc (45254%num) (L.lane_store view)) by output_ref.
 by rewrite E0 E1 E2 E3 ?ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions request_103_source.
Theorem request_95_source {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (95%num) (L.lane_store view)=C.fit (Fuint 64) (Store.acc (45250%num) (L.lane_store view)).
Proof.
 have E0 : Store.acc (95%num) (L.lane_store view)=C.fit (Fuint 64) (Store.acc (8169%num) (L.lane_store view)) by output_ref.
 have E1 : Store.acc (8169%num) (L.lane_store view)=C.fit (Fuint 64) (Store.acc (41686%num) (L.lane_store view)) by output_ref.
 have E2 : Store.acc (41686%num) (L.lane_store view)=C.fit (Fuint 64) (Store.acc (44976%num) (L.lane_store view)) by output_ref.
 have E3 : Store.acc (44976%num) (L.lane_store view)=C.fit (Fuint 64) (Store.acc (45250%num) (L.lane_store view)) by output_ref.
 by rewrite E0 E1 E2 E3 ?ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions request_95_source.
Theorem request_101_source {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (101%num) (L.lane_store view)=C.fit (Fuint 3) (Store.acc (44979%num) (L.lane_store view)).
Proof.
 have E0 : Store.acc (101%num) (L.lane_store view)=C.fit (Fuint 3) (Store.acc (8172%num) (L.lane_store view)) by output_ref.
 have E1 : Store.acc (8172%num) (L.lane_store view)=C.fit (Fuint 3) (Store.acc (41689%num) (L.lane_store view)) by output_ref.
 have E2 : Store.acc (41689%num) (L.lane_store view)=C.fit (Fuint 3) (Store.acc (44979%num) (L.lane_store view)) by output_ref.
 by rewrite E0 E1 E2 ?ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions request_101_source.
Theorem request_105_source {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 Store.acc (105%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (45255%num) (L.lane_store view)).
Proof.
 have E0 : Store.acc (105%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (8174%num) (L.lane_store view)) by output_ref.
 have E1 : Store.acc (8174%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (41691%num) (L.lane_store view)) by output_ref.
 have E2 : Store.acc (41691%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (44981%num) (L.lane_store view)) by output_ref.
 have E3 : Store.acc (44981%num) (L.lane_store view)=C.fit (Fuint 1) (Store.acc (45255%num) (L.lane_store view)) by output_ref.
 by rewrite E0 E1 E2 E3 ?ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Print Assumptions request_105_source.
End DUTMemoryRequestRouting.
