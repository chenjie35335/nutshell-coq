From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion ActualFlatEdgeView
 ActualRegisterLane LoSelectedPath LoSelectedPathFacts ReferenceAddPathTypeMembers
 ReferenceRFSharedMetadata ReferenceRFSharedASTCertificates
 ReferenceRFSharedTypeCertificates ReferenceRFSharedRegisterView
 ReferenceRFRegisterContracts ParameterizedRFTransitionCone.
Module ReferenceRFSharedInvalidHold.









Definition invalid_edges p : seq selected_edge := [::
 RefConnection (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p) (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_alias_node p);
 RefNode (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_alias_node p) (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_mux_node p);
 MuxNode (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_mux_node p) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_signal p))
   (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.active_value_node p) (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node p) false;
 RefNode (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.hold_value_node p) (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.now_input p);
 RefConnection (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.now_input p) (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p)].
Lemma invalid_edge_statements p :
 map edge_statement (invalid_edges p) = NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.invalid_path_statements p.
Proof. reflexivity. Qed.
Lemma pending_certificate : all (fun p =>
 all x0_pending_filter (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.invalid_path_statements p)) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_certificate : all (fun p =>
 (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_signal p == (9772%num)) && (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_reset p == (8902%num))) NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env TE.vtyp NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes.
Lemma controls p : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.valid_signal p = (9772%num) /\ NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_reset p = (8902%num).
Proof.
 move=> Member. have Check := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ control_certificate Member.
 move/andP: Check => [/eqP Valid /eqP Reset]. exact (conj Valid Reset).
Qed.
Local Transparent firrtl.LoCircuit.LoCircuit.pending.
Lemma edge_pending p edge : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes -> List.In edge (invalid_edges p) ->
 List.In (edge_statement edge) (firrtl.LoCircuit.LoCircuit.pending lo_module_0_stmts).
Proof.
 move=> Member InEdge.
 have Mapped := List.in_map edge_statement _ _ InEdge.
 change (List.In (edge_statement edge) (map edge_statement (invalid_edges p))) in Mapped.
 rewrite invalid_edge_statements in Mapped.
 have Actual : List.In (edge_statement edge) lo_module_0_stmts.
 { apply (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statement_member p _ Member).
   unfold NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statements. apply List.in_or_app. right.
   apply List.in_or_app. left. exact Mapped. }
 unfold firrtl.LoCircuit.LoCircuit.pending. apply List.filter_In. split; first exact Actual.
 have Row := firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ pending_certificate Member.
 exact (firrtl.LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ Row Mapped).
Qed.
Local Opaque firrtl.LoCircuit.LoCircuit.pending.
Lemma edge_equations p {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 List.Forall (selected_edge_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (invalid_edges p).
Proof.
 move=> Member. apply List.Forall_forall. move=> edge InEdge.
 have Pending := edge_pending p edge Member InEdge.
 destruct edge; cbn [selected_edge_equation edge_statement] in Pending |- *.
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_connections view _ _ Pending).
 - exact (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Lemma edge_types p {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 List.Forall (selected_edge_types (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) (invalid_edges p).
Proof.
 move=> Member. have [Out [Mux [Active [Hold Now]]]] := NutProof.ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.lane_types p view Member.
 apply List.Forall_forall. move=> edge InEdge.
 cbn [invalid_edges List.In] in InEdge.
 repeat destruct InEdge as [Equal|InEdge]; try contradiction; subst edge;
 cbn [selected_edge_types]; tauto.
Qed.
(* This theorem concerns the combinational architectural next output only.
   No reset, instruction encoding, privilege, or DUT/reference equality premise. *)
Theorem lane_invalid_port p {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Invalid. have [ValidID _] := controls p Member.
 have Ready : List.Forall (edge_ready choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) (invalid_edges p).
 { apply selected_path_ready_from_facts.
   - exact (edge_types p view Member).
   - exact (edge_equations p view Member).
   - apply List.Forall_forall. move=> edge InEdge.
     cbn [invalid_edges List.In] in InEdge.
     repeat destruct InEdge as [Equal|InEdge]; try contradiction; subst edge;
     cbn [selected_edge_condition firrtl.LoFormalExpr.LoFormalExpr.formal_value_at]; try exact I.
     by rewrite ValidID Invalid. }
 have Connected : path_connected (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p) (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (invalid_edges p).
 { cbn [invalid_edges path_connected edge_sink edge_source]; repeat split; reflexivity. }
 exact (selected_path_value choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)
   _ _ (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) Ready Connected).
Qed.
Lemma lane_zero p {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 TE.vtyp (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.zero_node p) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64 /\
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.zero_node p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = nseq 64 false.
Proof.
 move=> Member. apply (ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.reference_zero_node view).
 apply type_source_snode_pending. apply (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statement_member p _ Member).
 unfold NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_statements. apply List.in_or_app. left. right. right. left. reflexivity.
Qed.
(* Physical next register storage additionally observes the reset mux. *)
Theorem lane_invalid_next p {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false] ->
 is_zero (Store.acc (8902%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = true ->
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 firrtl.LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
Proof.
 move=> Member Invalid Reset.
 have [_ ResetID] := controls p Member.
 have [ZeroType _] := lane_zero p view Member.
 have [PortType _] := NutProof.ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.lane_types p view Member.
 have Port := lane_invalid_port p view Member Invalid.
 have [word [Driver Next]] := ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 rewrite (firrtl.LoFormalExpr.LoFormalExpr.invalid_free_value (NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver p) choices phase [::]
   (firrtl.LoFormalExpr.LoFormalExpr.ConnectionBody (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p)) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   Logic.eq_refl) in Driver.
 have Word := Some_inj Driver. rewrite -Word in Next.
 unfold NutProof.ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.lane_driver in Next.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lane_reset p))
   (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.zero_node p)) (@Eref VarOrder.T (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.next_output p))
   (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) ZeroType PortType) in Next.
 rewrite !NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ResetID Reset Port NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent in Next.
 exact Next.
Qed.
Theorem lane_invalid_next_exact p choices p0 p1 older i0 s0 i1 s1
 (before:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (after:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after) = [::false] ->
 is_zero (Store.acc (8902%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after)) = true ->
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (firrtl.LoCircuit.LoCircuit.next_registers (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store after).
Proof.
 move=> Member Invalid Reset.
 rewrite (lane_invalid_next p after Member Invalid Reset).
 apply NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width.
 exact (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_width p choices p0 p1 older i0 s0 i1 s1 before after Member).
Qed.
Theorem lane_invalid_three_views p choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) : List.In p NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.lanes ->
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) = [::false] ->
 is_zero (Store.acc (8902%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1)) = true ->
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v2) =
 Store.acc (NutProof.ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.current_register p) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1).
Proof.
 move=> Member Invalid Reset.
 rewrite (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views p choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Member).
 exact (lane_invalid_next_exact p choices p0 p1 older i0 s0 i1 s1 v0 v1 Member Invalid Reset).
Qed.
Print Assumptions lane_invalid_port.
Print Assumptions lane_invalid_next.
Print Assumptions lane_invalid_three_views.
End ReferenceRFSharedInvalidHold.
