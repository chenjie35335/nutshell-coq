From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone QueuePacketWriteSemantics MemoryQueueAcceptedWrite MemoryQueueWriterBindings.
Module DUTMemoryReportWidthRoute.
Definition positions := [::63861;63866;63871;63876;63881;63896;63897;63904;63905;64714;64718;56717;56721;55792;55796;55955;55959].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63861;lo_module_0_stmt_63866;lo_module_0_stmt_63871;lo_module_0_stmt_63876;lo_module_0_stmt_63881;lo_module_0_stmt_63896;lo_module_0_stmt_63897;lo_module_0_stmt_63904;lo_module_0_stmt_63905;lo_module_0_stmt_64714;lo_module_0_stmt_64718;lo_module_0_stmt_56717;lo_module_0_stmt_56721;lo_module_0_stmt_55792;lo_module_0_stmt_55796;lo_module_0_stmt_55955;lo_module_0_stmt_55959].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(5%num,Fuint 7);(988%num,Fuint 7);(980%num,Fuint 7);(7686%num,Fuint 7);(7682%num,Fuint 7);(8448%num,Fuint 7);(8440%num,Fuint 7)].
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
Theorem active_report_widths {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 is_zero(Store.acc (1808%num)(L.lane_store view))=false ->
 (is_zero(Store.acc (13%num)(L.lane_store view))=false ->
 Store.acc (8448%num)(L.lane_store view)=C.fit(Fuint 7)(Store.acc (5%num)(L.lane_store view))) /\
 (is_zero(Store.acc (13%num)(L.lane_store view))=true ->
 is_zero(Store.acc (11%num)(L.lane_store view))=false ->
 Store.acc (8440%num)(L.lane_store view)=C.fit(Fuint 7)(Store.acc (5%num)(L.lane_store view))).
Proof.
 move=> Response.
 have T5:TE.vtyp (5%num)(V.view_types view)=Fuint 7 by typed.
 have T988:TE.vtyp (988%num)(V.view_types view)=Fuint 7 by typed.
 have T980:TE.vtyp (980%num)(V.view_types view)=Fuint 7 by typed.
 have T7686:TE.vtyp (7686%num)(V.view_types view)=Fuint 7 by typed.
 have T7682:TE.vtyp (7682%num)(V.view_types view)=Fuint 7 by typed.
 have T8448:TE.vtyp (8448%num)(V.view_types view)=Fuint 7 by typed.
 have T8440:TE.vtyp (8440%num)(V.view_types view)=Fuint 7 by typed.
 have [T1820 E1820]:=P.node_legacy choices phase [::] _ _ (1820%num) _ (V.view_nodes view (1820%num) (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Eref VarOrder.T (5%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1820.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 in T1820.
 cbn in T1820.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E1820.
 cbn [LoFirrtl.type_of_fexpr] in E1820.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 in E1820.
 have [T1814 E1814]:=P.node_legacy choices phase [::] _ _ (1814%num) _ (V.view_nodes view (1814%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Eref VarOrder.T (5%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1814.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 in T1814.
 cbn in T1814.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E1814.
 cbn [LoFirrtl.type_of_fexpr] in E1814.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 in E1814.
 have [T1807 E1807]:=P.node_legacy choices phase [::] _ _ (1807%num) _ (V.view_nodes view (1807%num) (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1820%num))) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1807.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 in T1807.
 cbn in T1807.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E1807.
 cbn [LoFirrtl.type_of_fexpr] in E1807.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 in E1807.
 have [T1794 E1794]:=P.node_legacy choices phase [::] _ _ (1794%num) _ (V.view_nodes view (1794%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1814%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1794.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 in T1794.
 cbn in T1794.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E1794.
 cbn [LoFirrtl.type_of_fexpr] in E1794.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 in E1794.
 have [T1786 E1786]:=P.node_legacy choices phase [::] _ _ (1786%num) _ (V.view_nodes view (1786%num) (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1807%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1786.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 in T1786.
 cbn in T1786.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E1786.
 cbn [LoFirrtl.type_of_fexpr] in E1786.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 in E1786.
 have [T1793 E1793]:=P.node_legacy choices phase [::] _ _ (1793%num) _ (V.view_nodes view (1793%num) (@Eref VarOrder.T (1794%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1793.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 in T1793.
 cbn in T1793.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E1793.
 cbn [LoFirrtl.type_of_fexpr] in E1793.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 in E1793.
 have [T987 E987]:=P.node_legacy choices phase [::] _ _ (987%num) _ (V.view_nodes view (987%num) (@Eref VarOrder.T (1793%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T987.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 in T987.
 cbn in T987.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E987.
 cbn [LoFirrtl.type_of_fexpr] in E987.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 in E987.
 have [T1785 E1785]:=P.node_legacy choices phase [::] _ _ (1785%num) _ (V.view_nodes view (1785%num) (@Eref VarOrder.T (1786%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T1785.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 ?T987 in T1785.
 cbn in T1785.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E1785.
 cbn [LoFirrtl.type_of_fexpr] in E1785.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 ?T987 in E1785.
 have [T979 E979]:=P.node_legacy choices phase [::] _ _ (979%num) _ (V.view_nodes view (979%num) (@Eref VarOrder.T (1785%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T979.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 ?T987 ?T1785 in T979.
 cbn in T979.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E979.
 cbn [LoFirrtl.type_of_fexpr] in E979.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 ?T987 ?T1785 in E979.
 have E988:=reference view (988%num) (987%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have E980:=reference view (980%num) (979%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have E7686:=reference view (7686%num) (988%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have E7682:=reference view (7682%num) (980%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have [T8447 E8447]:=P.node_legacy choices phase [::] _ _ (8447%num) _ (V.view_nodes view (8447%num) (@Eref VarOrder.T (7686%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T8447.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 ?T987 ?T1785 ?T979 in T8447.
 cbn in T8447.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E8447.
 cbn [LoFirrtl.type_of_fexpr] in E8447.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 ?T987 ?T1785 ?T979 in E8447.
 have [T8439 E8439]:=P.node_legacy choices phase [::] _ _ (8439%num) _ (V.view_nodes view (8439%num) (@Eref VarOrder.T (7682%num)) ltac:(member)) erefl.
 cbn [LoFirrtl.type_of_fexpr] in T8439.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 ?T987 ?T1785 ?T979 ?T8447 in T8439.
 cbn in T8439.
 rewrite ?P.value_mux ?P.value_ref ?P.value_literal in E8439.
 cbn [LoFirrtl.type_of_fexpr] in E8439.
 rewrite ?T5 ?T988 ?T980 ?T7686 ?T7682 ?T8448 ?T8440 ?T1820 ?T1814 ?T1807 ?T1794 ?T1786 ?T1793 ?T987 ?T1785 ?T979 ?T8447 in E8439.
 have E8448:=reference view (8448%num) (8447%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 have E8440:=reference view (8440%num) (8439%num) 7 ltac:(cbn [statements List.In];tauto) ltac:(cbn [typed_fields List.In];tauto).
 split.
 - move=> Read.
   rewrite ?E8440 ?E8448 ?E8439 ?E8447 ?E7682 ?E7686 ?E980 ?E988 ?E979 ?E1785 ?E987 ?E1793 ?E1786 ?E1794 ?E1807 ?E1814 ?E1820.
   rewrite Response Read .
   cbn -[C.fit zext]. rewrite ?zext0 ?P.fit_idempotent. reflexivity.
 - move=> NotRead Write.
   rewrite ?E8440 ?E8448 ?E8439 ?E8447 ?E7682 ?E7686 ?E980 ?E988 ?E979 ?E1785 ?E987 ?E1793 ?E1786 ?E1794 ?E1807 ?E1814 ?E1820.
   rewrite Response NotRead Write .
   cbn -[C.fit zext]. rewrite ?zext0 ?P.fit_idempotent. reflexivity.
Qed.
Print Assumptions active_report_widths.
End DUTMemoryReportWidthRoute.
