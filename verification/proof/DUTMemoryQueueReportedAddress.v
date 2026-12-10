From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone QueuePacketWriteSemantics MemoryQueueAcceptedWrite MemoryQueueWriterBindings.
From NutProof Require Import MemoryQueueControlEdge.
Module DUTMemoryQueueReportedAddress.
Definition positions := [::55367;55366;55230;55368;55729;55728;55231;55350;55349;55119;55351;55722;55721;55120].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_55367;lo_module_0_stmt_55366;lo_module_0_stmt_55230;lo_module_0_stmt_55368;lo_module_0_stmt_55729;lo_module_0_stmt_55728;lo_module_0_stmt_55231;lo_module_0_stmt_55350;lo_module_0_stmt_55349;lo_module_0_stmt_55119;lo_module_0_stmt_55351;lo_module_0_stmt_55722;lo_module_0_stmt_55721;lo_module_0_stmt_55120].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(9211%num,Fuint 1);(8826%num,Fuint 1);(8824%num,Fuint 64);(9210%num,Fuint 64);(8442%num,Fuint 64);(9294%num,Fuint 1);(8838%num,Fuint 1);(8836%num,Fuint 64);(9293%num,Fuint 64);(8450%num,Fuint 64)].
Lemma pending_filters : all x0_pending_filter statements=true.
Proof. vm_compute. reflexivity. Qed.
Lemma initial_types : all X0TypeEnvironment.X0TypeEnvironment.wire_initial_check typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Lemma type_frames : all (fun kv=>all (X0ConnectionEquations.X0ConnectionEquations.type_node_outside kv.1) lo_module_0_stmts) typed_fields=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids.
Lemma field_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier typ :
 List.In (identifier,typ) typed_fields ->
 TE.vtyp identifier (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 move=> Member.
 have Initial:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ initial_types Member.
 have Outside:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ type_frames Member.
 cbn [X0TypeEnvironment.X0TypeEnvironment.wire_initial_check] in Initial. move/eqP:Initial=>Initial.
 exact (ActualRegisterLane.ActualRegisterLane.lane_type_from_frame view identifier typ Initial Outside).
Qed.
Lemma member st : List.In st statements -> List.In st lo_module_0_stmts.
Proof.
 rewrite rows. move=> Member. apply List.in_map_iff in Member as [position [Equal Member]]. subst st.
 have /andP[Bound Has]:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ positions_valid Member.
 rewrite <-segment_source_denote.
 apply (type_source_leaf_inclusion segment_source_table segment_source_tree (Nat.div position 128) Has).
 exact (type_source_nth_member (@Sskip VarOrder.T) _ _ Bound).
Qed.
Lemma statement_pending st : List.In st statements -> List.In st (LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member. have Full:=member st Member.
 have Kept:=LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_filters Member.
 unfold LoCircuit.LoCircuit.pending. apply List.filter_In. split; [exact Full|exact Kept].
Qed.
Print Assumptions field_type.
Print Assumptions statement_pending.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module L:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module P:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module M:=MemoryQueueWriterBindings.MemoryQueueWriterBindings.
Ltac member := apply statement_pending;cbn [statements List.In];tauto.
Ltac typed := apply field_type;cbn [typed_fields List.In];tauto.
Lemma reference {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) sink source width :
 List.In (@Sfcnct VarOrder.T sink (@Eref VarOrder.T source)) statements ->
 List.In (sink,Fuint width) typed_fields ->
 Store.acc sink (L.lane_store view)=C.fit (Fuint width)(Store.acc source (L.lane_store view)).
Proof.
 move=> Member Typ. exact (L.lane_reference_connection view sink source width (statement_pending _ Member) (field_type view _ _ Typ)).
Qed.
Lemma indicator choices phase path te store sink source :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T source) (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false])) ->
 Store.acc sink store=[::~~is_zero(Store.acc source store)].
Proof.
 move=> Equation.
 have [_ Value]:=P.node_legacy choices phase path te store sink _ Equation erefl.
 rewrite P.value_mux in Value.
 change (Store.acc sink store=C.fit (Fuint 1)(if ~~is_zero(Store.acc source store) then [::true] else [::false])) in Value.
 destruct (is_zero(Store.acc source store)) in Value |- *; exact Value.
Qed.
Theorem store_reported_payload {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (9211%num)(L.lane_store view))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload M.StoreAddress (L.lane_store view)=C.fit (Fuint 64)(Store.acc (8442%num)(L.lane_store view)).
Proof.
 move=> Enabled.
 have EIndicator:=V.view_nodes view (8825%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8444%num)) (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 have Indicator:=indicator choices phase [::] _ _ (8825%num) (8444%num) EIndicator.
 have V1:=reference view (8826%num) (8825%num) 1 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have V2:=reference view (9211%num) (8826%num) 1 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have Active:is_zero(Store.acc (8444%num)(L.lane_store view))=false.
 { case Zero:(is_zero(Store.acc (8444%num)(L.lane_store view))); last reflexivity.
   rewrite V2 V1 Indicator Zero in Enabled. discriminate Enabled. }
 have Left:TE.vtyp (8442%num)(V.view_types view)=Fuint 64 by typed.
 have EZero:=V.view_nodes view (9131%num) (@Econst VarOrder.T (Fuint 64) [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) ltac:(member).
 have [Right _]:=P.node_legacy choices phase [::] _ _ (9131%num) _ EZero erefl.
 change (TE.vtyp (9131%num)(V.view_types view)=Fuint 64) in Right.
 have EMux:=V.view_nodes view (8823%num) (@Emux VarOrder.T (@Eref VarOrder.T (8444%num)) (@Eref VarOrder.T (8442%num)) (@Eref VarOrder.T (9131%num))) ltac:(member).
 have [_ Value]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::] _ _ (8823%num) (@Eref VarOrder.T (8444%num)) (8442%num) (9131%num) 64 Left Right erefl EMux.
 rewrite P.value_ref Active in Value.
 have D1:=reference view (8824%num) (8823%num) 64 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have D2:=reference view (9210%num) (8824%num) 64 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 change (C.fit (Fuint 64)(Store.acc (9210%num)(L.lane_store view))=C.fit (Fuint 64)(Store.acc (8442%num)(L.lane_store view))).
 rewrite D2 D1 Value !P.fit_idempotent. reflexivity.
Qed.
Theorem load_reported_payload {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (9294%num)(L.lane_store view))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload M.LoadAddress (L.lane_store view)=C.fit (Fuint 64)(Store.acc (8450%num)(L.lane_store view)).
Proof.
 move=> Enabled.
 have EIndicator:=V.view_nodes view (8837%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (8452%num)) (@Econst VarOrder.T (Fuint 1) [::true]) (@Econst VarOrder.T (Fuint 1) [::false])) ltac:(member).
 have Indicator:=indicator choices phase [::] _ _ (8837%num) (8452%num) EIndicator.
 have V1:=reference view (8838%num) (8837%num) 1 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have V2:=reference view (9294%num) (8838%num) 1 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have Active:is_zero(Store.acc (8452%num)(L.lane_store view))=false.
 { case Zero:(is_zero(Store.acc (8452%num)(L.lane_store view))); last reflexivity.
   rewrite V2 V1 Indicator Zero in Enabled. discriminate Enabled. }
 have Left:TE.vtyp (8450%num)(V.view_types view)=Fuint 64 by typed.
 have EZero:=V.view_nodes view (9143%num) (@Econst VarOrder.T (Fuint 64) [::false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false]) ltac:(member).
 have [Right _]:=P.node_legacy choices phase [::] _ _ (9143%num) _ EZero erefl.
 change (TE.vtyp (9143%num)(V.view_types view)=Fuint 64) in Right.
 have EMux:=V.view_nodes view (8835%num) (@Emux VarOrder.T (@Eref VarOrder.T (8452%num)) (@Eref VarOrder.T (8450%num)) (@Eref VarOrder.T (9143%num))) ltac:(member).
 have [_ Value]:=QueuePacketWriteSemantics.QueuePacketWriteSemantics.mux_node choices phase [::] _ _ (8835%num) (@Eref VarOrder.T (8452%num)) (8450%num) (9143%num) 64 Left Right erefl EMux.
 rewrite P.value_ref Active in Value.
 have D1:=reference view (8836%num) (8835%num) 64 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have D2:=reference view (9293%num) (8836%num) 64 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 change (C.fit (Fuint 64)(Store.acc (9293%num)(L.lane_store view))=C.fit (Fuint 64)(Store.acc (8450%num)(L.lane_store view))).
 rewrite D2 D1 Value !P.fit_idempotent. reflexivity.
Qed.
Module Q:=MemoryQueueControlEdge.MemoryQueueControlEdge.
Definition address_field q:=match q with Q.LoadQueue=>M.LoadAddress|Q.StoreQueue=>M.StoreAddress end.
Definition report_address q:VarOrder.T:=match q with Q.LoadQueue=>8450%num|Q.StoreQueue=>8442%num end.
Definition address_index q:=match q with Q.LoadQueue=>1|Q.StoreQueue=>2 end.
Theorem reported_payload q {choices phase previous inputs states}(view:V.edge_view choices phase previous inputs states):
 is_zero(Store.acc(Q.input_valid q)(L.lane_store view))=false ->
 MemoryQueueAcceptedWrite.MemoryQueueAcceptedWrite.payload(address_field q)(L.lane_store view)=C.fit(Fuint 64)(Store.acc(report_address q)(L.lane_store view)).
Proof. destruct q;[exact(load_reported_payload view)|exact(store_reported_payload view)]. Qed.
Print Assumptions reported_payload.
End DUTMemoryQueueReportedAddress.
