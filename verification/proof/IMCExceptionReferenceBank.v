From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalNodeEquations.
From NutProof Require Import NutCoreModel TypeFlowCertificates ReferenceAddPathTypeMembers LoTypedNodeWidth LoSelectedPath LoSelectedPathFacts.
From NutProof Require ReferenceRFActiveEffectBindings ReferenceRFEffectSemantics ReferenceRFSharedTypeCertificates ReferenceRFSharedInvalidHold ReferenceRFSharedRegisterView.
From NutProof Require WBUALUWireFacts ActualReferenceReset.
From NutProof Require IMCExceptionFaultRows IMCExceptionFaultRowsAddress.
Module IMCExceptionReferenceBank.
(* Reuse the structural type and lane facts from the frozen
   ReferenceRFActiveEffect.v prefix, independently of the owner ledger.
   The remainder specializes the row interpretation to inactive writes. *)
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

Lemma inactive_rows_hold config store old rows :
 List.Forall (fun r=>row_active config store r=false) rows ->
 apply_rows config store old rows=low 64 old.
Proof.
 move=>Facts. induction Facts as [|row rows Head Facts IH]; first reflexivity.
 cbn [apply_rows]. by rewrite Head IH.
Qed.

Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionFaultRowsAddress.IMCExceptionFaultRowsAddress.
Local Notation lane := ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference.
Local Notation reg := ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register.
Local Notation active_node := ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.active_value_node.
Local Notation next_port := ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output.

(* The fault condition is checked on the actual reference edge. No
   knowledge of the destination or of the old register contents is needed. *)
Lemma fault_active_hold d {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) i :
 List.In d lanes ->
 is_zero (Store.acc (key i) (lane_store view))=false ->
 address_condition i (lane_store view) ->
 LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (active_node (lane d)) (lane_store view))=
 low 64 (Store.acc (reg (lane d)) (lane_store view)).
Proof.
 move=>Member Selected Failure.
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
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low Result.
 exact (inactive_rows_hold _ _ _ _ (inactive_from_address view i Selected Failure (config d))).
Qed.

Lemma fault_port_hold d {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) i :
 List.In d lanes ->
 is_zero (Store.acc (key i) (lane_store view))=false ->
 address_condition i (lane_store view) ->
 Store.acc (next_port (lane d)) (lane_store view)=low 64 (Store.acc (reg (lane d)) (lane_store view)).
Proof.
 move=>InLayouts Selected Failure. have Member:=lane_member d InLayouts.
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
 - exact (fault_active_hold d view i InLayouts Selected Failure).
Qed.

Theorem fault_next_hold d {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states) i :
 List.In d lanes ->
 is_zero (Store.acc 1297%num (lane_store view))=true ->
 is_zero (Store.acc (key i) (lane_store view))=false ->
 address_condition i (lane_store view) ->
 Store.acc (reg (lane d)) (LoCircuit.LoCircuit.next_registers (view_state view)) =
 low 64 (Store.acc (reg (lane d)) (lane_store view)).
Proof.
 move=>InLayouts Reset Selected Failure.
 have Member:=lane_member d InLayouts.
 set p:=ReferenceRFActiveEffectBindings.ReferenceRFActiveEffectBindings.lane_reference d.
 have [_ ResetID]:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.controls p Member.
 have [ZeroType Zero]:=ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.lane_zero p view Member.
 have [PortType _]:=ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.lane_types p view Member.
 have Port:=fault_port_hold d view i InLayouts Selected Failure.
 have [word [Driver Next]]:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 rewrite (LoFormalExpr.LoFormalExpr.invalid_free_value (ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p) choices phase [::] (LoFormalExpr.LoFormalExpr.ConnectionBody(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p)) (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) Logic.eq_refl) in Driver.
 have Word:=Some_inj Driver. rewrite -Word in Next.
 unfold ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver in Next.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_reset p)) (@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.zero_node p)) (@Eref VarOrder.T(ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p)) (ActualRegisterLane.ActualRegisterLane.lane_store view) (ActualFlatEdgeView.ActualFlatEdgeView.view_types view) ZeroType PortType) !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ResetID in Next.
 rewrite Next (ActualReferenceReset.ActualReferenceReset.reference_reset_equal view) Reset Port.
 by rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ (leqnn 64)).
Qed.

Theorem fault_next_two_views {choices p0 p1 older i0 s0 i1 s1}
 (before:edge_view choices p0 older i0 s0)
 (after:edge_view choices p1 s0 i1 s1) i d :
 List.In d lanes ->
 is_zero (Store.acc 1297%num (lane_store after))=true ->
 is_zero (Store.acc (key i) (lane_store after))=false ->
 address_condition i (lane_store after) ->
 Store.acc (reg (lane d)) (LoCircuit.LoCircuit.next_registers (view_state after)) =
 Store.acc (reg (lane d)) (LoCircuit.LoCircuit.next_registers (view_state before)).
Proof.
 move=>Member Reset Active Failed.
 have Lane:=lane_member d Member.
 have Carry:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views
    (lane d) choices p0 p1 older i0 s0 i1 s1 before after Lane.
 have Width:=ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_width
    (lane d) choices p0 p1 older i0 s0 i1 s1 before after Lane.
 by rewrite (fault_next_hold d after i Member Reset Active Failed) -Width low_size Carry.
Qed.
Print Assumptions fault_active_hold.
Print Assumptions fault_port_hold.
Print Assumptions fault_next_hold.
Print Assumptions fault_next_two_views.
End IMCExceptionReferenceBank.
