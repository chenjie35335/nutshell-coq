From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane MemoryQueueEnqueueBindings MemoryQueueWriterBindings RFWriteCone ALUWritebackPipelineContracts.
Module MemoryQueueEnqueueView.



Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.type_env TE.vtyp.
Ltac enq_member := apply MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.member_pending;
 cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In]; tauto.
Ltac enq_type := apply MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wire_type;
 cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wires List.In]; tauto.
Lemma ref_value {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements ->
 List.In (sink,Fuint width) MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wires ->
 Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Member Typed. exact (ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width
 (MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.member_pending _ Member)
 (MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wire_type choices phase previous inputs states view _ _ Typed)).
Qed.
Ltac enq_ref := apply ref_value;
 [cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto|
 cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.wires List.In];tauto].
Lemma validif_ref {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink gate source width :
 List.In (@Snode VarOrder.T sink (@Evalidif VarOrder.T (@Eref VarOrder.T gate) (@Eref VarOrder.T source))) MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements ->
 TE.vtyp source (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint width ->
 Store.acc gate (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] ->
 Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint width) (Store.acc source (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Member Typ Gate.
 have [_ [word [Eval Sink]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.member_pending _ Member).
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at] in Eval. rewrite Gate in Eval.
 inversion Eval; subst word. cbn [LoFirrtl.type_of_fexpr] in Sink. by rewrite Typ in Sink.
Qed.
Lemma validif_mask {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink gate :
 List.In (@Snode VarOrder.T sink (@Evalidif VarOrder.T (@Eref VarOrder.T gate) (@Econst VarOrder.T (Fuint 1) [::true]))) MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements ->
 Store.acc gate (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] ->
 Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true].
Proof.
 move=> Member Gate.
 have [_ [word [Eval Sink]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.member_pending _ Member).
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at] in Eval. rewrite Gate in Eval.
 inversion Eval; subst word. exact Sink.
Qed.
Lemma enable_mux {choices phase previous inputs states} (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink gate bit :
 List.In (@Snode VarOrder.T sink (@Emux VarOrder.T (@Eref VarOrder.T gate) (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false]))) MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements ->
 Store.acc gate (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit] ->
 Store.acc sink (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::bit].
Proof.
 move=> Member Gate.
 have [_ [word [Eval Sink]]] := NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view sink _ (MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.member_pending _ Member).
 cbn [firrtl.LoFormalExpr.LoFormalExpr.formal_value firrtl.LoFormalExpr.LoFormalExpr.formal_value_at LoFirrtl.type_of_fexpr] in Eval. rewrite Gate in Eval.
 destruct bit; inversion Eval; subst word; exact Sink.
Qed.
Lemma StoreWidth_ports choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e E :
 Store.acc (9226%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (9275%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] ->
 Store.acc (9234%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] /\
 (E=true -> Store.acc (9228%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (9236%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] /\
 Store.acc (9230%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9208%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 move=> Ptr Fire.
 have EN := enable_mux view (9233%num) (9275%num) E ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have EC : Store.acc (9234%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9233%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite EC EN; destruct E.
 move=> Active. subst E.
 have AN := validif_ref view (9235%num) (9275%num) (9226%num) 1 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MN := validif_mask view (9227%num) (9275%num) ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have DN := validif_ref view (9229%num) (9275%num) (9208%num) 7 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MASK : Store.acc (9228%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9227%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have ADDR : Store.acc (9236%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9235%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have DATA : Store.acc (9230%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9229%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite MASK MN.
 split; first by rewrite ADDR AN Ptr; destruct e.
 by rewrite DATA DN ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma StoreData_ports choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e E :
 Store.acc (9226%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (9275%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] ->
 Store.acc (9244%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] /\
 (E=true -> Store.acc (9240%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (9245%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] /\
 Store.acc (9242%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9209%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 move=> Ptr Fire.
 have EN := enable_mux view (9233%num) (9275%num) E ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have EC : Store.acc (9244%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9233%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite EC EN; destruct E.
 move=> Active. subst E.
 have AN := validif_ref view (9235%num) (9275%num) (9226%num) 1 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MN := validif_mask view (9227%num) (9275%num) ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have DN := validif_ref view (9241%num) (9275%num) (9209%num) 64 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MASK : Store.acc (9240%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9227%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have ADDR : Store.acc (9245%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9235%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have DATA : Store.acc (9242%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9241%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite MASK MN.
 split; first by rewrite ADDR AN Ptr; destruct e.
 by rewrite DATA DN ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma StoreAddress_ports choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e E :
 Store.acc (9226%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (9275%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] ->
 Store.acc (9253%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] /\
 (E=true -> Store.acc (9249%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (9254%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] /\
 Store.acc (9251%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9210%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 move=> Ptr Fire.
 have EN := enable_mux view (9233%num) (9275%num) E ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have EC : Store.acc (9253%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9233%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite EC EN; destruct E.
 move=> Active. subst E.
 have AN := validif_ref view (9235%num) (9275%num) (9226%num) 1 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MN := validif_mask view (9227%num) (9275%num) ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have DN := validif_ref view (9250%num) (9275%num) (9210%num) 64 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MASK : Store.acc (9249%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9227%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have ADDR : Store.acc (9254%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9235%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have DATA : Store.acc (9251%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9250%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite MASK MN.
 split; first by rewrite ADDR AN Ptr; destruct e.
 by rewrite DATA DN ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma LoadWidth_ports choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e E :
 Store.acc (9309%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (9358%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] ->
 Store.acc (9317%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] /\
 (E=true -> Store.acc (9311%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (9319%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] /\
 Store.acc (9313%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9291%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 move=> Ptr Fire.
 have EN := enable_mux view (9316%num) (9358%num) E ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have EC : Store.acc (9317%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9316%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite EC EN; destruct E.
 move=> Active. subst E.
 have AN := validif_ref view (9318%num) (9358%num) (9309%num) 1 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MN := validif_mask view (9310%num) (9358%num) ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have DN := validif_ref view (9312%num) (9358%num) (9291%num) 7 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MASK : Store.acc (9311%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9310%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have ADDR : Store.acc (9319%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9318%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have DATA : Store.acc (9313%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 7) (Store.acc (9312%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite MASK MN.
 split; first by rewrite ADDR AN Ptr; destruct e.
 by rewrite DATA DN ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Lemma LoadAddress_ports choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e E :
 Store.acc (9309%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (9358%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] ->
 Store.acc (9336%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] /\
 (E=true -> Store.acc (9332%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (9337%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] /\
 Store.acc (9334%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9293%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 move=> Ptr Fire.
 have EN := enable_mux view (9316%num) (9358%num) E ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have EC : Store.acc (9336%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9316%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite EC EN; destruct E.
 move=> Active. subst E.
 have AN := validif_ref view (9318%num) (9358%num) (9309%num) 1 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MN := validif_mask view (9310%num) (9358%num) ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) Fire.
 have DN := validif_ref view (9333%num) (9358%num) (9293%num) 64 ltac:(cbn [MemoryQueueEnqueueBindings.MemoryQueueEnqueueBindings.statements List.In];tauto) ltac:(enq_type) Fire.
 have MASK : Store.acc (9332%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9310%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have ADDR : Store.acc (9337%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (9318%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 have DATA : Store.acc (9334%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (9333%num) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) by enq_ref.
 split; first by rewrite MASK MN.
 split; first by rewrite ADDR AN Ptr; destruct e.
 by rewrite DATA DN ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent.
Qed.
Definition pointer (f:MemoryQueueWriterBindings.MemoryQueueWriterBindings.field) : VarOrder.T := match f with
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth => 9226%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData => 9226%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress => 9226%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth => 9309%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadAddress => 9309%num
 end.
Definition fire (f:MemoryQueueWriterBindings.MemoryQueueWriterBindings.field) : VarOrder.T := match f with
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth => 9275%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData => 9275%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress => 9275%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth => 9358%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadAddress => 9358%num
 end.
Definition payload (f:MemoryQueueWriterBindings.MemoryQueueWriterBindings.field) : VarOrder.T := match f with
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth => 9208%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreData => 9209%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreAddress => 9210%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth => 9291%num
 | MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadAddress => 9293%num
 end.
Theorem actual_enqueue_ports f choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) e E :
 Store.acc (pointer f) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] ->
 Store.acc (fire f) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] ->
 Store.acc (en0 (MemoryQueueWriterBindings.MemoryQueueWriterBindings.write_port f)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::E] /\
 (E=true -> Store.acc (mask (MemoryQueueWriterBindings.MemoryQueueWriterBindings.write_port f)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::true] /\
 Store.acc (addr0 (MemoryQueueWriterBindings.MemoryQueueWriterBindings.write_port f)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::e] /\
 Store.acc (data0 (MemoryQueueWriterBindings.MemoryQueueWriterBindings.write_port f)) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 firrtl.LoCircuit.LoCircuit.fit (data_type (MemoryQueueWriterBindings.MemoryQueueWriterBindings.memory f)) (Store.acc (payload f) (firrtl.LoCircuit.LoCircuit.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)))).
Proof.
 destruct f.
 - exact (StoreWidth_ports choices phase previous inputs states view e E).
 - exact (StoreData_ports choices phase previous inputs states view e E).
 - exact (StoreAddress_ports choices phase previous inputs states view e E).
 - exact (LoadWidth_ports choices phase previous inputs states view e E).
 - exact (LoadAddress_ports choices phase previous inputs states view e E).
Qed.
Print Assumptions actual_enqueue_ports.
End MemoryQueueEnqueueView.
