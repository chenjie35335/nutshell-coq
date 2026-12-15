From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ReferenceAddPathTypeMembers NutCoreModel NutCoreSegmentCertificates TypeFlowCertificates OriginalX0Assertion OriginalALUAssertion ActualFlatEdgeView ValueFlowCertificates ActualRegisterLane ParameterizedRFTransitionCone QueuePacketWriteSemantics MemoryQueueAcceptedWrite MemoryQueueWriterBindings.
Module DUTMemoryReportAddressRoute.
Definition positions := [::63853;63854;63855;63856;63859;63869;63879;63902;63903;64717;56720;55795;55958;63849;63850;63851;63852;63864;63874;63894;63895;64713;56716;55791;55954].
Definition statements : seq LoCircuit.LoCircuit.stmt := [::lo_module_0_stmt_63853;lo_module_0_stmt_63854;lo_module_0_stmt_63855;lo_module_0_stmt_63856;lo_module_0_stmt_63859;lo_module_0_stmt_63869;lo_module_0_stmt_63879;lo_module_0_stmt_63902;lo_module_0_stmt_63903;lo_module_0_stmt_64717;lo_module_0_stmt_56720;lo_module_0_stmt_55795;lo_module_0_stmt_55958;lo_module_0_stmt_63849;lo_module_0_stmt_63850;lo_module_0_stmt_63851;lo_module_0_stmt_63852;lo_module_0_stmt_63864;lo_module_0_stmt_63874;lo_module_0_stmt_63894;lo_module_0_stmt_63895;lo_module_0_stmt_64713;lo_module_0_stmt_56716;lo_module_0_stmt_55791;lo_module_0_stmt_55954].
Definition source_at position := nth (@Sskip VarOrder.T)
 (segment_source_table (Nat.div position 128)) (Nat.modulo position 128).
Lemma rows : statements=map source_at positions.
Proof. vm_compute. reflexivity. Qed.
Lemma positions_valid : all (fun position=>
 (Nat.modulo position 128 < size (segment_source_table (Nat.div position 128))) &&
 type_source_has_leaf (Nat.div position 128) segment_source_tree) positions=true.
Proof. vm_compute. reflexivity. Qed.
Definition typed_fields : seq (VarOrder.T * fgtyp) := [::(9%num,Fuint 39);(982%num,Fuint 64);(7683%num,Fuint 64);(8442%num,Fuint 64);(990%num,Fuint 64);(7687%num,Fuint 64);(8450%num,Fuint 64)].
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
Lemma unary_ref op source store te :
 firrtl.LoCircuit.LoCircuit.value(@Eprim_unop VarOrder.T op(@Eref VarOrder.T source))store te=
 LoFirrtl.eunop_op op(TE.vtyp source te)(Store.acc source store).
Proof. reflexivity. Qed.
Lemma singleton_extract word : size word= 1 ->extract 0 0 word=word.
Proof. move=>Width. change(high 1(low 1 word)=word). by rewrite -Width low_size high_size. Qed.
Lemma sign_extract_fit word:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 38 38 word)))=extract 38 38 word.
Proof.
 have Width:size(extract 38 38 word)= 1 by rewrite size_extract.
 rewrite(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width)(singleton_extract _ Width).
 exact(NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width).
Qed.
Lemma sign_prefix word:
 firrtl.LoCircuit.LoCircuit.fit(Fuint 25)(if ~~is_zero(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 0 0(firrtl.LoCircuit.LoCircuit.fit(Fuint 1)(extract 38 38 word))))then ones 25 else zeros 25)=
 if is_zero(extract 38 38 word)then zeros 25 else ones 25.
Proof. rewrite sign_extract_fit. case:(is_zero(extract 38 38 word));reflexivity. Qed.
Definition address_format word := firrtl.LoCircuit.LoCircuit.fit(Fuint 64)(word ++ (if is_zero(extract 38 38 word)then zeros 25 else ones 25)).
Theorem active_store_address {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 13%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=true ->
 is_zero(Store.acc 11%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8442%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=address_format(Store.acc 9%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Response Read Write.
 have T9:TE.vtyp 9%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 by typed.
 have T982:TE.vtyp 982%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7683:TE.vtyp 7683%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T8442:TE.vtyp 8442%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T990:TE.vtyp 990%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7687:TE.vtyp 7687%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T8450:TE.vtyp 8450%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have [T1829 E1829]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1829%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1829%num (@Eprim_unop VarOrder.T (Uextr 38 38) (@Eref VarOrder.T (9%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1829.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 in T1829. cbn in T1829.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1829.
 cbn[LoFirrtl.type_of_fexpr]in E1829. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 in E1829.
 have [T1828 E1828]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1828%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1828%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (1829%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1828.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 in T1828. cbn in T1828.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1828.
 cbn[LoFirrtl.type_of_fexpr]in E1828. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 in E1828.
 have [T1827 E1827]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1827%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1827%num (@Emux VarOrder.T (@Eref VarOrder.T (1828%num)) (@Econst VarOrder.T (Fuint 25) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 25) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1827.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 in T1827. cbn in T1827.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1827.
 cbn[LoFirrtl.type_of_fexpr]in E1827. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 in E1827.
 have [T1826 E1826]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1826%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1826%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (1827%num)) (@Eref VarOrder.T (9%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1826.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 in T1826. cbn in T1826.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1826.
 cbn[LoFirrtl.type_of_fexpr]in E1826. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 in E1826.
 have [T1822 E1822]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1822%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1822%num (@Emux VarOrder.T (@Eref VarOrder.T (11%num)) (@Eref VarOrder.T (1826%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1822.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 in T1822. cbn in T1822.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1822.
 cbn[LoFirrtl.type_of_fexpr]in E1822. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 in E1822.
 have [T1810 E1810]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1810%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1810%num (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Econst VarOrder.T (Fuint 1) [:: false]) (@Eref VarOrder.T (1822%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1810.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 in T1810. cbn in T1810.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1810.
 cbn[LoFirrtl.type_of_fexpr]in E1810. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 in E1810.
 have [T1788 E1788]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1788%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1788%num (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1810%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1788.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 in T1788. cbn in T1788.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1788.
 cbn[LoFirrtl.type_of_fexpr]in E1788. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 in E1788.
 have [T1787 E1787]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1787%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1787%num (@Eref VarOrder.T (1788%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1787.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1788 in T1787. cbn in T1787.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1787.
 cbn[LoFirrtl.type_of_fexpr]in E1787. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1788 in E1787.
 have [T981 E981]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 981%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 981%num (@Eref VarOrder.T (1787%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T981.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1788 ?T1787 in T981. cbn in T981.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E981.
 cbn[LoFirrtl.type_of_fexpr]in E981. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1788 ?T1787 in E981.
 have E982:=reference view 982%num 981%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E7683:=reference view 7683%num 982%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T8441 E8441]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 8441%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8441%num (@Eref VarOrder.T (7683%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T8441.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1788 ?T1787 ?T981 in T8441. cbn in T8441.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E8441.
 cbn[LoFirrtl.type_of_fexpr]in E8441. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1829 ?T1828 ?T1827 ?T1826 ?T1822 ?T1810 ?T1788 ?T1787 ?T981 in E8441.
 have E8442:=reference view 8442%num 8441%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 rewrite ?E8442 ?E8441 ?E7683 ?E982 ?E981 ?E1787 ?E1788 ?E1810 ?E1822 ?E1826 ?E1827 ?E1828 ?E1829.
 rewrite Response Read Write.
 unfold address_format.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext extract is_zero].
 rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite sign_prefix. reflexivity.
Qed.
Theorem active_load_address {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 is_zero(Store.acc 1808%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 is_zero(Store.acc 13%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view))=false ->
 Store.acc 8450%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)=address_format(Store.acc 9%num(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Response Read.
 have T9:TE.vtyp 9%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 39 by typed.
 have T982:TE.vtyp 982%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7683:TE.vtyp 7683%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T8442:TE.vtyp 8442%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T990:TE.vtyp 990%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T7687:TE.vtyp 7687%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have T8450:TE.vtyp 8450%num(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64 by typed.
 have [T1832 E1832]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1832%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1832%num (@Eprim_unop VarOrder.T (Uextr 38 38) (@Eref VarOrder.T (9%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1832.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 in T1832. cbn in T1832.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1832.
 cbn[LoFirrtl.type_of_fexpr]in E1832. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 in E1832.
 have [T1831 E1831]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1831%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1831%num (@Eprim_unop VarOrder.T (Uextr 0 0) (@Eref VarOrder.T (1832%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1831.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 in T1831. cbn in T1831.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1831.
 cbn[LoFirrtl.type_of_fexpr]in E1831. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 in E1831.
 have [T1830 E1830]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1830%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1830%num (@Emux VarOrder.T (@Eref VarOrder.T (1831%num)) (@Econst VarOrder.T (Fuint 25) [:: true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]) (@Econst VarOrder.T (Fuint 25) [:: false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1830.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 in T1830. cbn in T1830.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1830.
 cbn[LoFirrtl.type_of_fexpr]in E1830. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 in E1830.
 have [T1825 E1825]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1825%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1825%num (@Eprim_binop VarOrder.T Bcat (@Eref VarOrder.T (1830%num)) (@Eref VarOrder.T (9%num))) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1825.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 in T1825. cbn in T1825.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1825.
 cbn[LoFirrtl.type_of_fexpr]in E1825. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 in E1825.
 have [T1816 E1816]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1816%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1816%num (@Emux VarOrder.T (@Eref VarOrder.T (13%num)) (@Eref VarOrder.T (1825%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1816.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 in T1816. cbn in T1816.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1816.
 cbn[LoFirrtl.type_of_fexpr]in E1816. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 in E1816.
 have [T1796 E1796]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1796%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1796%num (@Emux VarOrder.T (@Eref VarOrder.T (1808%num)) (@Eref VarOrder.T (1816%num)) (@Econst VarOrder.T (Fuint 1) [:: false])) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1796.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 in T1796. cbn in T1796.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1796.
 cbn[LoFirrtl.type_of_fexpr]in E1796. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 in E1796.
 have [T1795 E1795]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 1795%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 1795%num (@Eref VarOrder.T (1796%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T1795.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1796 in T1795. cbn in T1795.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E1795.
 cbn[LoFirrtl.type_of_fexpr]in E1795. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1796 in E1795.
 have [T989 E989]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 989%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 989%num (@Eref VarOrder.T (1795%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T989.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1796 ?T1795 in T989. cbn in T989.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E989.
 cbn[LoFirrtl.type_of_fexpr]in E989. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1796 ?T1795 in E989.
 have E990:=reference view 990%num 989%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have E7687:=reference view 7687%num 990%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 have [T8449 E8449]:=NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase[::] _ _ 8449%num _ (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view 8449%num (@Eref VarOrder.T (7687%num)) ltac:(member)) erefl.
 cbn[LoFirrtl.type_of_fexpr]in T8449.
 rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1796 ?T1795 ?T989 in T8449. cbn in T8449.
 rewrite ?unary_ref ?LoExpressionFacts.value_binary ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in E8449.
 cbn[LoFirrtl.type_of_fexpr]in E8449. rewrite ?T9 ?T982 ?T7683 ?T8442 ?T990 ?T7687 ?T8450 ?T1832 ?T1831 ?T1830 ?T1825 ?T1816 ?T1796 ?T1795 ?T989 in E8449.
 have E8450:=reference view 8450%num 8449%num 64 ltac:(cbn[statements List.In];tauto)ltac:(cbn[typed_fields List.In];tauto).
 rewrite ?E8450 ?E8449 ?E7687 ?E990 ?E989 ?E1795 ?E1796 ?E1816 ?E1825 ?E1830 ?E1831 ?E1832.
 rewrite Response Read.
 unfold address_format.
 cbn -[firrtl.LoCircuit.LoCircuit.fit zext extract is_zero].
 rewrite ?zext0 ?NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 rewrite sign_prefix. reflexivity.
Qed.
Print Assumptions active_store_address.
Print Assumptions active_load_address.
End DUTMemoryReportAddressRoute.
