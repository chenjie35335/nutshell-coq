From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoSelectedPath LoSelectedPathFacts ReferenceAddPathEdgeTypes LoTypedNodeWidth.
From NutProof Require ReferenceRFIndexedReadBindings ReferenceRFSharedTypeCertificates ActualFlatEdgeView ActualRegisterLane RFReadComparison.
Module ReferenceRFIndexedRead.
Import ReferenceRFIndexedReadBindings.ReferenceRFIndexedReadBindings.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp ports wide_nodes source_type_nodes wide_targets.
Lemma wide_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id : List.In id wide_targets -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 64.
Proof.
 intro Member. apply (checked_type_targets_sound ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.frontier wide_nodes wide_targets (Fuint 64) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=>[key typ] Front. apply (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.field_type view). apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
   exact(TFN.all_list_member _ _ _ _ ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.frontier_field_certificate Front).
 - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) wide_nodes).
   apply List.Forall_forall. intros st MemberNode.
   have Tag:=TFN.all_list_member _ _ _ _ wide_tags MemberNode.
   have Actual:=wide_member st MemberNode. destruct st; try discriminate Tag.
   apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact wide_flow.
 - exact Member.
Qed.
Lemma source_type_width p {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ports ->
 TE.vtyp (read_source p) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size(Store.acc (read_source p) (ActualRegisterLane.ActualRegisterLane.lane_store view))=5.
Proof.
 intro Member. have Target:List.In (read_source p) source_targets by exact(List.in_map _ _ _ Member).
 have Typ:TE.vtyp (read_source p) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
 { apply (checked_type_targets_sound [::] source_type_nodes source_targets (Fuint 5) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
   - constructor.
   - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) source_type_nodes).
     apply List.Forall_forall. intros st InNodes.
     have Tag:=TFN.all_list_member _ _ _ _ source_tags InNodes.
     have Actual:=source_member st InNodes. destruct st; try discriminate Tag.
     apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
   - exact source_flow.
   - exact Target. }
 split; first exact Typ.
 have InSinks:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ source_coverage Target).
 apply List.in_map_iff in InSinks as [st [Sink MemberNode]].
 have Tag:=TFN.all_list_member _ _ _ _ source_tags MemberNode.
 have Actual:=source_member st MemberNode.
 destruct st; try discriminate Tag. cbn [node_sink] in Sink.
 rewrite <- Sink in Typ |- *.
 eapply (typed_node_value_width choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 - apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact Typ.
Qed.
Lemma actual_index p {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ports ->
 let word:=Store.acc(read_source p)(ActualRegisterLane.ActualRegisterLane.lane_store view) in to_nat word<32 /\ word=from_nat 5(to_nat word).
Proof.
 cbn zeta. intro Member. have [_ Width]:=source_type_width p view Member. split.
 - have Bound:=to_nat_bounded(Store.acc(read_source p)(ActualRegisterLane.ActualRegisterLane.lane_store view)). by rewrite Width in Bound.
 - have Encoding:=from_nat_to_nat(Store.acc(read_source p)(ActualRegisterLane.ActualRegisterLane.lane_store view)). rewrite Width in Encoding. symmetry. exact Encoding.
Qed.
Lemma nonzero_members : all(fun i=>i \in indices)(rev nonzero_indices)=true.
Proof. vm_compute. reflexivity. Qed.
Local Transparent wide_targets wide_nodes.
Lemma zero_hold_target : hold_identifier 0 \in wide_targets=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque wide_targets wide_nodes.
Lemma forall_take (A:Type)(P:A->Prop) n items : List.Forall P items -> List.Forall P(take n items).
Proof. intro All. revert n. induction All as [|head tail Head Tail IH];intros [|n];cbn[take];constructor;auto. Qed.
Lemma path_connected_read p index : List.In index indices -> path_connected (read_root p) (read_leaf p index) (read_edges p index).
Proof.
 intro Index. cbn[indices iota List.In] in Index.
 repeat destruct Index as [Equal|Index]; try contradiction; subst index;
 vm_compute; repeat split; reflexivity.
Qed.
Lemma edge_equation {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) edge : List.In (edge_statement edge) all_statements ->
 selected_edge_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) edge.
Proof.
 intro Member. have Pending:=statement_pending _ Member.
 destruct edge;cbn[selected_edge_equation edge_statement] in Pending |- *;
 first [exact(ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending)|exact(ActualFlatEdgeView.ActualFlatEdgeView.view_connections view _ _ Pending)].
Qed.
Lemma full_equations p selected {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ports ->
 List.Forall (selected_edge_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) (full_edges p selected).
Proof.
 intro Member. apply List.Forall_forall. intros edge InEdges. apply (edge_equation view).
 have Mapped:=List.in_map edge_statement _ _ InEdges.
 change(List.In(edge_statement edge)(map edge_statement(full_edges p 0))) in Mapped.
 unfold all_statements. apply List.in_or_app. left. apply List.in_concat.
 exists (map edge_statement(full_edges p 0)++[::default_statement p]). split.
 - exact(List.in_map _ _ _ Member).
 - apply List.in_or_app. left. exact Mapped.
Qed.
Lemma full_types p selected {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ports ->
 List.Forall (selected_edge_types(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) (full_edges p selected ++ map hold_edge indices ++ map bank_edge indices).
Proof.
 intro Member. apply (covered_selected_edges_types _ wide_targets).
 - exact(TFN.all_list_member _ _ _ _ edge_type_coverage Member).
 - exact(wide_type view).
Qed.
Lemma full_conditions choices phase path te store p index : List.In index indices ->
 TE.vtyp(read_source p)te=Fuint 5 -> Store.acc(read_source p)store=from_nat 5 index ->
 List.Forall (selected_edge_condition choices phase path te store)(full_edges p index).
Proof.
 intros Index SourceType Encoding.
 have CheckIndex:=TFN.all_list_member _ _ _ _ literal_checks Index.
 move/andP:CheckIndex=>[_ SelectedBound].
 apply List.Forall_forall. intros edge InEdges.
 apply List.in_map_iff in InEdges as[number [Equal Number]]. subst edge.
 have NumberMember:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ (TFN.all_list_member _ _ _ _ nonzero_members Number).
 have Check:=TFN.all_list_member _ _ _ _ literal_checks NumberMember.
 move/andP:Check=>[/andP[Width /eqP Padded] NumberBound].
 unfold mux_edge,selected_edge_condition.
 exact(RFReadComparison.RFReadComparison.formal_comparison_index choices phase path (LoFormalExpr.LoFormalExpr.NodeBody(mux_identifier p number)) [::0]
 te store (read_parameters p number) index SourceType Encoding (size_from_nat _ _) Width Padded SelectedBound NumberBound).
Qed.
Lemma full_to_read (P:selected_edge->Prop) p index : List.Forall P(full_edges p index) -> List.Forall P(read_edges p index).
Proof.
 intro All. change(List.Forall P(mux_edge p index 31::map(mux_edge p index)(rev(iota 1 30)))) in All.
 inversion All as[|head tail Head Tail]. constructor;first exact Head. apply forall_take. exact Tail.
Qed.
Theorem mux_value p index {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ports -> List.In index indices ->
 Store.acc(read_source p)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5 index ->
 Store.acc(read_root p)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(read_leaf p index)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Member Index Encoding. have [SourceType _]:=source_type_width p view Member.
 apply(selected_path_value choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view) (mux_edge p index 31)
 (take(31-index)(map(mux_edge p index)(rev(iota 1 30)))) (read_leaf p index)).
 - apply selected_path_ready_from_facts.
   + apply full_to_read. exact(proj1(proj1(List.Forall_app (selected_edge_types(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) (full_edges p index) (map hold_edge indices ++ map bank_edge indices))(full_types p index view Member))).
   + apply full_to_read. exact(full_equations p index view Member).
   + apply full_to_read. exact(full_conditions choices phase [::] _ _ p index Index SourceType Encoding).
 - exact(path_connected_read p index Index).
Qed.
Lemma bank_value p index {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ports -> List.In index indices ->
 Store.acc(hold_identifier index)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(bank_identifier index)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Member Index.
 have [_ BankTypes]:=proj1(List.Forall_app (selected_edge_types(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) (full_edges p 0) (map hold_edge indices ++ map bank_edge indices))(full_types p 0 view Member).
 have [Holds Banks]:=proj1(List.Forall_app (selected_edge_types(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) (map hold_edge indices) (map bank_edge indices)) BankTypes.
 apply(selected_path_value choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(hold_edge index)[::bank_edge index](bank_identifier index)).
 - apply selected_path_ready_from_facts.
   + constructor;first exact(proj1(List.Forall_forall _ _) Holds _ (List.in_map _ _ _ Index)).
     constructor;first exact(proj1(List.Forall_forall _ _) Banks _ (List.in_map _ _ _ Index)). constructor.
   + constructor.
     * apply(edge_equation view). unfold all_statements. apply List.in_or_app. right. apply List.in_or_app. left. exact(List.in_map _ _ _ Index).
     * constructor;last constructor. apply(edge_equation view). unfold all_statements. apply List.in_or_app. right. apply List.in_or_app. right. exact(List.in_map _ _ _ Index).
   + constructor;first exact I. constructor;first exact I. constructor.
 - cbn[path_connected edge_source edge_sink hold_edge bank_edge]. repeat split;reflexivity.
Qed.
Lemma default_value p {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ports ->
 Store.acc(read_source p)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5 0 ->
 Store.acc(read_default p)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(hold_identifier 0)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intros Member Encoding. have [SourceType _]:=source_type_width p view Member.
 have HoldType:=wide_type view (hold_identifier 0)(ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in _ _ _ zero_hold_target).
 have Pending:List.In(default_statement p)(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply statement_pending. unfold all_statements. apply List.in_or_app. left. apply List.in_concat.
   exists(map edge_statement(full_edges p 0)++[::default_statement p]). split;first exact(List.in_map _ _ _ Member).
   apply List.in_or_app. right. left. reflexivity. }
 have [SinkType [word [Value Sink]]]:=ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending.
 have Cond:=RFReadComparison.RFReadComparison.formal_comparison_index choices phase [::] (LoFormalExpr.LoFormalExpr.NodeBody(read_default p)) [::0]
 (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(ActualRegisterLane.ActualRegisterLane.lane_store view)(read_parameters p 0) 0 SourceType Encoding (size_from_nat _ _) Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl.
 have Defined:=LoFormalExpr.LoFormalExpr.true_validif_value choices phase [::] (LoFormalExpr.LoFormalExpr.NodeBody(read_default p)) [::]
 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison(read_parameters p 0)) (@Eref VarOrder.T(hold_identifier 0)) (ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 [::true] (Store.acc(hold_identifier 0)(ActualRegisterLane.ActualRegisterLane.lane_store view)) Cond Logic.eq_refl Logic.eq_refl.
 change(LoFormalExpr.LoFormalExpr.formal_value choices phase [::](LoFormalExpr.LoFormalExpr.NodeBody(read_default p))
 (@Evalidif VarOrder.T(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison(read_parameters p 0))(@Eref VarOrder.T(hold_identifier 0)))
 (ActualRegisterLane.ActualRegisterLane.lane_store view)(ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Some(Store.acc(hold_identifier 0)(ActualRegisterLane.ActualRegisterLane.lane_store view))) in Defined.
 rewrite Defined in Value. have Word:=Some_inj Value.
 cbn[LoFirrtl.type_of_fexpr] in Sink. rewrite HoldType -Word in Sink. exact Sink.
Qed.
Theorem actual_read p {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ports ->
 let index:=to_nat(Store.acc(read_source p)(ActualRegisterLane.ActualRegisterLane.lane_store view)) in
 Store.acc(read_root p)(ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(bank_identifier index)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 cbn zeta. intro Member. set index:=to_nat(Store.acc(read_source p)(ActualRegisterLane.ActualRegisterLane.lane_store view)).
 have [Bound Encoding]:=actual_index p view Member.
 have Index:List.In index indices.
 { apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in. rewrite /indices mem_iota add0n leq0n. exact Bound. }
 rewrite(mux_value p index view Member Index Encoding).
 unfold read_leaf. case Zero:(index==0).
 - move/eqP:Zero=>Same. have ZeroEncoding:=Encoding.
   change(Store.acc(read_source p)(ActualRegisterLane.ActualRegisterLane.lane_store view)=from_nat 5 index) in ZeroEncoding.
   rewrite Same in ZeroEncoding.
   rewrite Same (default_value p view Member ZeroEncoding).
   rewrite(bank_value p 0 view Member (or_introl Logic.eq_refl)).
   by rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 - rewrite(bank_value p index view Member Index). exact(ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent _ _).
Qed.
Print Assumptions actual_read.
Print Assumptions source_type_width.
Print Assumptions default_value.
End ReferenceRFIndexedRead.
