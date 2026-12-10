From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoTypedNodeWidth LoSelectedPath LoSelectedPathFacts.
From NutProof Require ReferenceRFActiveEffectBindings ReferenceRFEffectSemantics ReferenceRFSharedTypeCertificates ReferenceRFSharedInvalidHold ReferenceRFSharedRegisterView.
From NutProof Require CheckerIssueStoreOrigin EXIssueHistoryPrefix EXFunctionJointHistory EXTokenHistoryValidity.
From NutProof Require ReferenceRFSharedInitialization.
Module ReferenceRFActiveEffect.
Import ReferenceRFEffectSemantics.ReferenceRFEffectSemantics.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_fields.
Lemma inherited_types {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) targets typ :
 check_type_targets targets typ (propagate_node_types ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.nodes (frontier_type_table ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.frontier))=true ->
 forall id, List.In id targets -> TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=typ.
Proof.
 intros Certificate id Member.
 apply (checked_type_targets_sound ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.frontier ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.nodes targets typ (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - apply List.Forall_forall. move=> [key ty] Front.
   apply (ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.field_type view). apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in.
   exact (TFN.all_list_member _ _ _ _ ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.frontier_field_certificate Front).
 - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.nodes).
   apply List.Forall_forall. move=> st InNodes.
   have Tag:=TFN.all_list_member _ _ _ _ ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.node_tag_certificate InNodes.
   have Actual:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.node_member st InNodes.
   destruct st; try discriminate Tag.
   apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact Certificate.
 - exact Member.
Qed.
Lemma wide_type {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.wide_targets -> wide (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) id.
Proof. exact (inherited_types view _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.wide_flow_certificate id). Qed.
Lemma destination_type_width {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) id :
 List.In id ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_fields ->
 TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5 /\ size(Store.acc id (ActualRegisterLane.ActualRegisterLane.lane_store view))=5.
Proof.
 intro Member. have Typ:TE.vtyp id (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)=Fuint 5.
 { apply (checked_type_targets_sound [::] ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_nodes ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_fields (Fuint 5) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
   - constructor.
   - apply (formal_node_equations_give_type_equations choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_nodes).
     apply List.Forall_forall. intros st InNodes.
     have Tag:=TFN.all_list_member _ _ _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_tag_certificate InNodes.
     have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_type_member st InNodes.
     destruct st; try discriminate Tag.
     apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
   - exact ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_flow_certificate.
   - exact Member. }
 split; first exact Typ.
 rewrite <- ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_sink_certificate in Member.
 apply List.in_map_iff in Member as [st [Sink Member]].
 have Tag:=TFN.all_list_member _ _ _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_tag_certificate Member.
 have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.destination_member st Member.
 destruct st; try discriminate Tag.
 cbn [ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.node_sink] in Sink. subst id.
 eapply (typed_node_value_width choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
 - apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
 - exact Typ.
Qed.
Lemma actual_equations {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.all_nodes.
Proof.
 apply List.Forall_forall. intros st Member.
 have Tag:=TFN.all_list_member _ _ _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.node_tag_certificate Member.
 have Actual:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.node_member st Member.
 destruct st; try discriminate Tag.
 apply (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view). apply type_source_snode_pending. exact Actual.
Qed.
Lemma lane_member d : List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes -> List.In (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.
Proof. intro Member. rewrite <- ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_projection. exact (List.in_map _ _ _ Member). Qed.
Lemma lane_encoding d : List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes -> encoding (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.config d).
Proof.
 intro Member. have Cert:=TFN.all_list_member _ _ _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.encoding_certificate Member.
 move/andP: Cert=>[/andP [Width Index] /eqP Enc]. exact (conj Width (conj Index Enc)).
Qed.
Lemma lane_rows_typed {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (row_typed (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Proof.
 apply List.Forall_forall. intros row Member. split.
 - apply (wide_type view). unfold ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.wide_targets. apply List.in_or_app. left. exact (List.in_map _ _ _ Member).
 - have Cert:=TFN.all_list_member _ _ _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.row_destination_certificate Member.
   destruct (row_destination row) as [id|] eqn:Dest; last exact I.
   apply (destination_type_width view). apply ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.typed_mem_to_list_in. exact Cert.
Qed.
Lemma lane_paths_typed d {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 List.Forall (List.Forall (wide (ActualFlatEdgeView.ActualFlatEdgeView.view_types view))) (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.row_paths d).
Proof.
 intros Member. apply List.Forall_forall. intros path Path.
 apply List.Forall_forall. intros id Id. apply (wide_type view).
 unfold ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.wide_targets. apply List.in_or_app. right. apply List.in_or_app. left.
 apply List.in_concat. exists path. split; last exact Id.
 apply List.in_concat. exists (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.row_paths d). split; last exact Path.
 exact (List.in_map _ _ _ Member).
Qed.
Lemma lane_equations d {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 List.Forall (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)) (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.canonical_nodes d).
Proof.
 intros Member. apply List.Forall_forall. intros st InNodes.
 apply (proj1 (List.Forall_forall _ _) (actual_equations view)).
 unfold ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.all_nodes. apply List.in_concat. exists (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.canonical_nodes d). split; last exact InNodes.
 exact (List.in_map _ _ _ Member).
Qed.
Lemma hold_value p {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node p) (ActualRegisterLane.ActualRegisterLane.lane_store view)=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Member.
 have E:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.edge_equations p view Member. have Tys:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.edge_types p view Member.
 inversion E as [|a aa Ea E1]. inversion E1 as [|b bb Eb E2]. inversion E2 as [|c cc Ec E3].
 inversion Tys as [|ta taa Ta T1]. inversion T1 as [|tb tbb Tb T2]. inversion T2 as [|tc tcc Tc T3].
 have Ready:List.Forall (edge_ready choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view))
 [::RefNode (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node p) (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.now_input p); RefConnection (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.now_input p) (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p)].
 { apply selected_path_ready_from_facts; [exact T3|exact E3|]. constructor; first exact I. constructor; first exact I. constructor. }
 apply (selected_path_value choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) Ready).
 cbn [path_connected edge_sink edge_source]. repeat split; reflexivity.
Qed.
Definition effect index store old := apply_rows (LaneConfig index 0) store old ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows.
Lemma same_index config1 config2 store old rows : lane_index config1=lane_index config2 ->
 apply_rows config1 store old rows=apply_rows config2 store old rows.
Proof.
 intro Equal. induction rows as [|row rest IH]; first reflexivity.
 cbn [apply_rows]. unfold row_active. rewrite Equal IH. reflexivity.
Qed.
Theorem active_effect d {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.active_value_node (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view))=
 effect (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro Member.
 have Root:=eqP (TFN.all_list_member _ _ _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.root_certificate Member).
 have Valid:=TFN.all_list_member _ _ _ _ ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.layout_certificate Member.
 have Base:wide (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)).
 { apply (wide_type view). unfold ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.wide_targets. apply List.in_or_app. right. apply List.in_or_app. right. exact (List.in_map _ _ _ Member). }
 have Hold:=hold_value (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) view (lane_member d Member).
 have Result:=layout_value choices phase [::] (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.config d) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view)
 (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view)) ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.rows
 (lane_encoding d Member) Base (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.row_paths d) Valid (lane_rows_typed view) (lane_paths_typed d view Member) (lane_equations d view Member).
 rewrite Hold ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 64)) in Result.
 specialize (Result Logic.eq_refl). rewrite Root in Result.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Result. apply same_index. reflexivity.
Qed.
Print Assumptions active_effect.
Theorem port_effect d {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view)=
 if is_zero(Store.acc (9772%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))
 then low 64(Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view))
 else effect (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view) (Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro InLayouts. have Member:=lane_member d InLayouts.
 set p:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d.
 have [ValidID _]:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.controls p Member.
 have [Out [Mux [Active [Hold Now]]]]:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.lane_types p view Member.
 have Equations:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.edge_equations p view Member.
 inversion Equations as [|a aa E0 Tail0]. inversion Tail0 as [|b bb E1 Tail1]. inversion Tail1 as [|c cc E2 Tail2].
 have Conn:=WBUALUWireFacts.wbu_uint64_connection choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ E0 Out.
 have Alias:=WBUALUWireFacts.wbu_uint64_node_ref choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ E1 Mux.
 have [Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (ActualRegisterLane.ActualRegisterLane.lane_store view) _ _ E2 Logic.eq_refl.
 rewrite -Typ Mux in Value.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_signal p)) (@Eref VarOrder.T (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.active_value_node p)) (@Eref VarOrder.T (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node p)) (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Active Hold) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ValidID in Value.
 rewrite Conn Alias Value !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 case E:(is_zero(Store.acc (9772%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - rewrite (hold_value p view Member) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low. reflexivity.
 - exact (active_effect d view InLayouts).
Qed.
Definition transition index store old :=
 if is_zero(Store.acc (8902%num) store) then
 if is_zero(Store.acc (9772%num) store) then low 64 old else effect index store old
 else from_nat 64 0.
Theorem actual_next d {choices phase previous inputs states}
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 transition (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view) (Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 intro InLayouts. have Member:=lane_member d InLayouts.
 set p:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d.
 have [_ ResetID]:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.controls p Member.
 have [ZeroType Zero]:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.lane_zero p view Member.
 have [PortType _]:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.lane_types p view Member.
 have Port:=port_effect d view InLayouts.
 have [word [Driver Next]]:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p) choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p)) (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Driver.
 have Word:=Some_inj Driver. rewrite -Word in Next.
 unfold ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver in Next.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_reset p)) (@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.zero_node p)) (@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p)) (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) ZeroType PortType) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ResetID in Next.
 rewrite Next. unfold transition. case Reset:(is_zero(Store.acc (8902%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))).
 - rewrite Port. case Valid:(is_zero(Store.acc (9772%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))).
   + rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 64)). reflexivity.
   + apply apply_rows_fit.
 - rewrite Zero. reflexivity.
Qed.
Print Assumptions port_effect.
Print Assumptions actual_next.

Definition owned_transition index store (slot:option nat) old :=
 if is_zero(Store.acc (8902%num) store) then
 match slot with Some _=>effect index store old |None=>low 64 old end
 else from_nat 64 0.
Theorem checker_owned_effect choices k states tokens stores
 (History:EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores)
 previous inputs (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) previous inputs states) :
 (forall d, List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (LoCircuit.LoCircuit.next_registers(ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=
 owned_transition (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)
 (Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store view))) /\
 (forall owner, EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens=Some owner ->
 exists issue_store, stores owner=Some issue_store /\ Nat.lt owner k /\
 Store.acc (9773%num) (ActualRegisterLane.ActualRegisterLane.lane_store view)=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word(Store.acc (8378%num) issue_store)).
Proof.
 have [_ [_ Valid]]:=EXTokenHistoryValidity.EXTokenHistoryValidity.history_slot_validity choices k states tokens
 (EXFunctionHistoryRaw.EXFunctionHistoryRaw.history_projects_tokens choices k states tokens stores History) _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
 split.
 - intros d Member. rewrite (actual_next d view Member).
   unfold transition,owned_transition.
   change (EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens) = ~~is_zero(Store.acc (9772%num) (ActualRegisterLane.ActualRegisterLane.lane_store view))) in Valid. destruct(EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens) as [owner|] eqn:Slot;
   cbn [EXWBCheckerTokenStep.EXWBCheckerTokenStep.occupied] in Valid;
   destruct(is_zero(Store.acc (9772%num)(ActualRegisterLane.ActualRegisterLane.lane_store view))) eqn:Bit; try discriminate Valid; reflexivity.
 - intros owner Slot.
   have [issue_store At]:=CheckerIssueStoreOrigin.CheckerIssueStoreOrigin.checker_has_recorded_issue_store choices k states tokens stores History owner Slot.
   have Bound:=EXIssueHistoryPrefix.EXIssueHistoryPrefix.recorded_before choices k states tokens stores History owner issue_store At.
   have [words [Words Projection]]:=EXFunctionHistory.EXFunctionHistory.history_instruction_projection choices k states tokens stores History.
   have [_ [_ Instruction]]:=EXFunctionJointHistory.EXFunctionJointHistory.word_history_correspondence choices k states tokens words Words _ (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   have Word:=Instruction owner Slot. rewrite (Projection owner) At in Word.
   exists issue_store. split; first exact At. split; first exact Bound. exact Word.
Qed.
Print Assumptions checker_owned_effect.

Record ledger_event := LedgerEvent { event_cycle:nat; event_store:Store.t; event_owner:option nat }.
Definition physical_event choices e : Prop :=
 exists older inputs states tokens stores,
 EXFunctionHistory.EXFunctionHistory.origin_history choices (event_cycle e) states tokens stores /\
 exists view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle (event_cycle e)) older inputs states,
 event_store e=ActualRegisterLane.ActualRegisterLane.lane_store view /\
 event_owner e=EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens.
Definition apply_event index e old := owned_transition index (event_store e) (event_owner e) old.
Definition replay index events := foldr (apply_event index) (from_nat 64 0) events.
Definition recorded_event k stores e : Prop := forall owner, event_owner e=Some owner ->
 exists issue_store, stores owner=Some issue_store /\ Nat.lt owner k /\
 Store.acc (9773%num) (event_store e)=EXWBCheckerInstructionHistory.EXWBCheckerInstructionHistory.checker_word(Store.acc (8378%num) issue_store).
Lemma record_preserves_event k store stores e : recorded_event k stores e ->
 recorded_event k.+1 (EXFunctionHistory.EXFunctionHistory.record_issue k store stores) e.
Proof.
 intros Recorded owner Slot. have [issue_store [At [Bound Word]]]:=Recorded owner Slot.
 exists issue_store. split.
 - rewrite (EXIssueHistoryPrefix.EXIssueHistoryPrefix.record_old k store stores owner Bound). exact At.
 - split; last exact Word. exact (Nat.lt_trans _ _ _ Bound (Nat.lt_succ_diag_r k)).
Qed.
Inductive ledger_history (choices:LoFormalExpr.LoFormalExpr.invalid_choices) : nat -> LoCircuit.LoCircuit.circuit_state -> EXWBCheckerTokenStep.EXWBCheckerTokenStep.tokens -> (nat -> option Store.t) -> seq ledger_event -> Prop :=
| ledger_first : forall initial_inputs initial k inputs states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) initial inputs states),
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k) 1 [::lo_module_0] (0%num) [::] initial inputs false=Some states ->
 ledger_history choices k states EXWBCheckerTokenHistory.EXWBCheckerTokenHistory.empty_tokens (fun _=>None) [::]
| ledger_next : forall k older i0 s0 i1 s1 tokens stores events
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k) older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) s0 i1 s1),
 ledger_history choices k s0 tokens stores events ->
 LoFormalCircuit.LoFormalCircuit.eval_module choices (LoFormalExpr.LoFormalExpr.Cycle k.+1) 1 [::lo_module_0] (0%num) [::] s0 i1 false=Some s1 ->
 ledger_history choices k.+1 s1 (EXWBCheckerTokenStep.EXWBCheckerTokenStep.advance_tokens k (ActualRegisterLane.ActualRegisterLane.lane_store v0) tokens)
 (EXFunctionHistory.EXFunctionHistory.record_issue k (ActualRegisterLane.ActualRegisterLane.lane_store v0) stores)
 (LedgerEvent k (ActualRegisterLane.ActualRegisterLane.lane_store v0) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)::events).

Theorem same_issue_reference_ledger choices k states tokens stores :
 EXFunctionHistory.EXFunctionHistory.origin_history choices k states tokens stores ->
 exists state events, LoCircuit.LoCircuit.state_at [::] states=Some state /\
 ledger_history choices k states tokens stores events /\
 List.Forall (physical_event choices) events /\
 List.Forall (recorded_event k stores) events /\
 forall d, List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (LoCircuit.LoCircuit.current_values state)=
 replay (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) events.
Proof.
 intro History. induction History as
 [initial_inputs initial k inputs states view Initialize Evaluate
 |k older i0 s0 i1 s1 tokens stores v0 v1 History IHledger Evaluate].
 - exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state view),[::]. split; first exact (ActualFlatEdgeView.ActualFlatEdgeView.view_root view).
   split; first exact (ledger_first choices initial_inputs initial k inputs states view Initialize Evaluate).
   split; first constructor. split; first constructor. intros d InLayouts.
   have Member:=lane_member d InLayouts. set p:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d.
   have [initial_state [InitialRoot [_ Zero]]]:=ReferenceRFSharedInitialization.ReferenceRFSharedInitialization.initial_lane_zero p choices initial_inputs initial Member Initialize.
   have [_ After]:=ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_declaration_frames p Member.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry view (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) 64 (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_clock p)
   (take (ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p) lo_module_0_stmts)
   (drop (ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.declaration_position p).+1 lo_module_0_stmts) initial_state InitialRoot
   (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_declaration_split p Member) After (ReferenceRFSharedFrameCertificates.ReferenceRFSharedFrameCertificates.lane_pending_frame p Member).
   rewrite Carry Zero. reflexivity.
 - destruct IHledger as [state [events [Root [Derived [Physical [Recorded Replay]]]]]].
   have Same:state=ActualFlatEdgeView.ActualFlatEdgeView.view_state v0.
   { have Other:=ActualFlatEdgeView.ActualFlatEdgeView.view_root v0. rewrite Root in Other. exact (Some_inj Other). }
   subst state.
   have [Updates Owner]:=checker_owned_effect choices k s0 tokens stores History older i0 v0.
   exists (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1),(LedgerEvent k (ActualRegisterLane.ActualRegisterLane.lane_store v0) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)::events).
   split; first exact(ActualFlatEdgeView.ActualFlatEdgeView.view_root v1).
   split; first exact (ledger_next choices k older i0 s0 i1 s1 tokens stores events v0 v1 Derived Evaluate).
   split.
   + constructor; last exact Physical.
     exists older,i0,s0,tokens,stores. split; first exact History.
     exists v0. split; reflexivity.
   + split.
     * constructor.
       -- apply record_preserves_event. exact Owner.
       -- apply List.Forall_forall. intros e Member.
       apply record_preserves_event.
       exact (proj1 (List.Forall_forall _ _) Recorded e Member).
     * intros d InLayouts. have Member:=lane_member d InLayouts.
     rewrite (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views (ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d) choices (LoFormalExpr.LoFormalExpr.Cycle k) (LoFormalExpr.LoFormalExpr.Cycle k.+1) older i0 s0 i1 s1 v0 v1 Member).
     rewrite (Updates d InLayouts).
     change (owned_transition (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store v0) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)
       (Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store v0))=
       owned_transition (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (ActualRegisterLane.ActualRegisterLane.lane_store v0) (EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token tokens)
       (replay (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) events)).
     rewrite (Replay d InLayouts). reflexivity.
Qed.
Print Assumptions same_issue_reference_ledger.

Theorem execute_reference_ledger choices initial_inputs initial k sample samples final :
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true=Some initial ->
 LoFormalCircuit.LoFormalCircuit.execute_samples choices k [::lo_module_0] (0%num) (sample::samples) initial=Some final ->
 exists cycle tokens state stores events,
 EXFunctionHistory.EXFunctionHistory.origin_history choices cycle final tokens stores /\
 LoCircuit.LoCircuit.state_at [::] final=Some state /\
 ledger_history choices cycle final tokens stores events /\
 List.Forall (physical_event choices) events /\ List.Forall (recorded_event cycle stores) events /\
 forall d,List.In d ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lanes ->
 Store.acc (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) (LoCircuit.LoCircuit.current_values state)=replay (ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_index(ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d)) events.
Proof.
 intros Initialize Run.
 have [cycle [tokens [state [stores [Tokens [Root [Valid [History Functions]]]]]]]]:=EXFunctionHistory.EXFunctionHistory.execute_nonempty_samples_function_correspondence choices initial_inputs initial k sample samples final Initialize Run.
 have [reference_state [events [ReferenceRoot [Derived [Physical [Recorded Replay]]]]]]:=same_issue_reference_ledger choices cycle final tokens stores History.
 exists cycle,tokens,reference_state,stores,events.
 exact (conj History (conj ReferenceRoot (conj Derived (conj Physical (conj Recorded Replay))))).
Qed.
Print Assumptions execute_reference_ledger.

End ReferenceRFActiveEffect.
