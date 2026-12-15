From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone QueuePacketWriteSemantics MemoryQueueAcceptedWrite MemoryQueueWriterBindings.
Module DUTMemoryReportDataRoute.
Definition positions := [::63860;63870;63880;63906;63907;64719;56722;55797;55960].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63860;lo_module_0_stmt_63870;lo_module_0_stmt_63880;lo_module_0_stmt_63906;lo_module_0_stmt_63907;lo_module_0_stmt_64719;lo_module_0_stmt_56722;lo_module_0_stmt_55797;lo_module_0_stmt_55960].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(7%num,Fuint 64);(978%num,Fuint 64);(7681%num,Fuint 64);(8438%num,Fuint 64)].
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
Theorem active_report_data {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 13%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 11%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8438%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc 7%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Response NotRead Write.
 have T7:TE.vtyp 7%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T978:TE.vtyp 978%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7681:TE.vtyp 7681%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T8438:TE.vtyp 8438%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have [T1821 E1821]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1821%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1821%num (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Eref VarOrder.T (7%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1821.
 rewrite ?T7 ?T978 ?T7681 ?T8438 in T1821. cbn in T1821.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1821.
 cbn[LoFirrtl.type_of_fexpr]in E1821. rewrite ?T7 ?T978 ?T7681 ?T8438 in E1821.
 have [T1809 E1809]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1809%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1809%num (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1821%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1809.
 rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 in T1809. cbn in T1809.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1809.
 cbn[LoFirrtl.type_of_fexpr]in E1809. rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 in E1809.
 have [T1784 E1784]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1784%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1784%num (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1809%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1784.
 rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 ?T1809 in T1784. cbn in T1784.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1784.
 cbn[LoFirrtl.type_of_fexpr]in E1784. rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 ?T1809 in E1784.
 have [T1783 E1783]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1783%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1783%num (@Eref VarOrder.T (1784%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1783.
 rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 ?T1809 ?T1784 in T1783. cbn in T1783.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1783.
 cbn[LoFirrtl.type_of_fexpr]in E1783. rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 ?T1809 ?T1784 in E1783.
 have [T977 E977]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 977%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 977%num (@Eref VarOrder.T (1783%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T977.
 rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 ?T1809 ?T1784 ?T1783 in T977. cbn in T977.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E977.
 cbn[LoFirrtl.type_of_fexpr]in E977. rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 ?T1809 ?T1784 ?T1783 in E977.
 have E978:=reference view 978%num 977%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E7681:=reference view 7681%num 978%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T8437 E8437]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 8437%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8437%num (@Eref VarOrder.T (7681%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T8437.
 rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 ?T1809 ?T1784 ?T1783 ?T977 in T8437. cbn in T8437.
 rewrite ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E8437.
 cbn[LoFirrtl.type_of_fexpr]in E8437. rewrite ?T7 ?T978 ?T7681 ?T8438 ?T1821 ?T1809 ?T1784 ?T1783 ?T977 in E8437.
 have E8438:=reference view 8438%num 8437%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 rewrite ?E8438 ?E8437 ?E7681 ?E978 ?E977 ?E1783 ?E1784 ?E1809 ?E1821.
 rewrite Response NotRead Write.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext]. rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent. reflexivity.
Qed.
Print Assumptions active_report_data.
End DUTMemoryReportDataRoute.
