From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone QueuePacketWriteSemantics MemoryQueueAcceptedWrite MemoryQueueWriterBindings.
Module DUTMemoryQueueReportedWidth.
Definition positions := [::55119;55122;55230;55233;55349;55354;55355;55366;55371;55372;55721;55724;55728;55731].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55119;lo_module_0_stmt_55122;lo_module_0_stmt_55230;lo_module_0_stmt_55233;lo_module_0_stmt_55349;lo_module_0_stmt_55354;lo_module_0_stmt_55355;lo_module_0_stmt_55366;lo_module_0_stmt_55371;lo_module_0_stmt_55372;lo_module_0_stmt_55721;lo_module_0_stmt_55724;lo_module_0_stmt_55728;lo_module_0_stmt_55731].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(9294%num,Fuint 1);(8838%num,Fuint 1);(9211%num,Fuint 1);(8826%num,Fuint 1);(9291%num,Fuint 7);(8832%num,Fuint 7);(9208%num,Fuint 7);(8820%num,Fuint 7);(8448%num,Fuint 7);(8440%num,Fuint 7)].
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all OX_T.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (OX_X.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=OX_N.all_list_member _ _ _ _ initial_types Member.
 have Outside:=OX_N.all_list_member _ _ _ _ type_frames Member.
 cbn [OX_T.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=OX_N.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=OX_N.all_list_member _ _ _ _ pending_filters Member.
 unfold OX_C.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions field_type.
Print Assumptions statement_pending.





Ltac member := apply statement_pending;cbn [statements List.In];tauto.
Ltac typed := apply field_type;cbn [typed_fields List.In];tauto.
Lemma reference {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) statements ->
 List.In (sink,Fuint width) typed_fields ->
 Store.acc sink (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint width)(Store.acc source (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Typ. exact (NutProof.ActualRegisterLane.ActualRegisterLane.lane_reference_connection view sink source width (statement_pending _ Member) (field_type view _ _ Typ)).
Qed.
Lemma indicator choices phase path te store sink source :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T source) (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false])) ->
 Store.acc sink store=[::~~is_zero(Store.acc source store)].
Proof.
 move=> Equation.
 have [_ Value]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation erefl.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 change (Store.acc sink store=firrtl.LoCircuit.LoCircuit.fit (Fuint 1)(if ~~is_zero(Store.acc source store) then [::true] else [::false])) in Value.
 destruct (is_zero(Store.acc source store)) in Value |- *; exact Value.
Qed.
Theorem load_reported_payload {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (9294%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload NutProof.MemoryQueueWriterBindings.MemoryQueueWriterBindings.LoadWidth (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (8448%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enabled.
 have EIndicator:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8837%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8452%num)) (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 have Indicator:=indicator choices phase [::] _ _ (8837%num) (8452%num) EIndicator.
 have V1:=reference view (8838%num) (8837%num) 1 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have V2:=reference view (9294%num) (8838%num) 1 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have Active:is_zero(Store.acc (8452%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc (8452%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))); last reflexivity.
   rewrite V2 V1 Indicator Zero in Enabled. discriminate Enabled. }
 have Left:TE.vtyp (8448%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have EZero:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9141%num) (@Econst VarOrder.T (Fuint 7) [::false;false;false;false;false;false;false]) ltac:(member).
 have [Right _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (9141%num) _ EZero erefl.
 change (TE.vtyp (9141%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7) in Right.
 have EMux:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8831%num) (@Emux VarOrder.T (@Eref VarOrder.T (8452%num)) (@Eref VarOrder.T (8448%num)) (@Eref VarOrder.T (9141%num))) ltac:(member).
 have [_ Value]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::] _ _ (8831%num) (@Eref VarOrder.T (8452%num)) (8448%num) (9141%num) 7 Left Right erefl EMux.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Active in Value.
 have D1:=reference view (8832%num) (8831%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have D2:=reference view (9291%num) (8832%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 change (firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (9291%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (8448%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 rewrite D2 D1 Value !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions load_reported_payload.
Theorem store_reported_payload {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (9211%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload NutProof.MemoryQueueWriterBindings.MemoryQueueWriterBindings.StoreWidth (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (8440%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Enabled.
 have EIndicator:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8825%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8444%num)) (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 have Indicator:=indicator choices phase [::] _ _ (8825%num) (8444%num) EIndicator.
 have V1:=reference view (8826%num) (8825%num) 1 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have V2:=reference view (9211%num) (8826%num) 1 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have Active:is_zero(Store.acc (8444%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false.
 { case Zero:(is_zero(Store.acc (8444%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))); last reflexivity.
   rewrite V2 V1 Indicator Zero in Enabled. discriminate Enabled. }
 have Left:TE.vtyp (8440%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7 by typed.
 have EZero:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (9129%num) (@Econst VarOrder.T (Fuint 7) [::false;false;false;false;false;false;false]) ltac:(member).
 have [Right _]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] _ _ (9129%num) _ EZero erefl.
 change (TE.vtyp (9129%num)(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 7) in Right.
 have EMux:=NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view (8819%num) (@Emux VarOrder.T (@Eref VarOrder.T (8444%num)) (@Eref VarOrder.T (8440%num)) (@Eref VarOrder.T (9129%num))) ltac:(member).
 have [_ Value]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::] _ _ (8819%num) (@Eref VarOrder.T (8444%num)) (8440%num) (9129%num) 7 Left Right erefl EMux.
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Active in Value.
 have D1:=reference view (8820%num) (8819%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have D2:=reference view (9208%num) (8820%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 change (firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (9208%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=firrtl.LoCircuit.LoCircuit.fit (Fuint 7)(Store.acc (8440%num)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))).
 rewrite D2 D1 Value !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions store_reported_payload.
End DUTMemoryQueueReportedWidth.
