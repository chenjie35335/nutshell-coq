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
Module M := ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module A := ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.
Module T := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition invalid_edges p : seq selected_edge := [::
 RefConnection (M.next_output p) (M.next_alias_node p);
 RefNode (M.next_alias_node p) (M.valid_mux_node p);
 MuxNode (M.valid_mux_node p) (@Eref VarOrder.T (M.valid_signal p))
   (M.active_value_node p) (M.hold_value_node p) false;
 RefNode (M.hold_value_node p) (M.now_input p);
 RefConnection (M.now_input p) (M.current_register p)].
Lemma invalid_edge_statements p :
 map edge_statement (invalid_edges p) = A.invalid_path_statements p.
Proof. reflexivity. Qed.
Lemma pending_certificate : all (fun p =>
 all x0_pending_filter (A.invalid_path_statements p)) M.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma control_certificate : all (fun p =>
 (M.valid_signal p == (9772%num)) && (M.lane_reset p == (8902%num))) M.lanes = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp M.lanes.
Lemma controls p : List.In p M.lanes ->
 M.valid_signal p = (9772%num) /\ M.lane_reset p = (8902%num).
Proof.
 move=> Member. have Check := N.all_list_member _ _ _ _ control_certificate Member.
 move/andP: Check => [/eqP Valid /eqP Reset]. exact (conj Valid Reset).
Qed.
Local Transparent C.pending.
Lemma edge_pending p edge : List.In p M.lanes -> List.In edge (invalid_edges p) ->
 List.In (edge_statement edge) (C.pending lo_module_0_stmts).
Proof.
 move=> Member InEdge.
 have Mapped := List.in_map edge_statement _ _ InEdge.
 change (List.In (edge_statement edge) (map edge_statement (invalid_edges p))) in Mapped.
 rewrite invalid_edge_statements in Mapped.
 have Actual : List.In (edge_statement edge) lo_module_0_stmts.
 { apply (A.lane_statement_member p _ Member).
   unfold A.lane_statements. apply List.in_or_app. right.
   apply List.in_or_app. left. exact Mapped. }
 unfold C.pending. apply List.filter_In. split; first exact Actual.
 have Row := N.all_list_member _ _ _ _ pending_certificate Member.
 exact (N.all_list_member _ _ _ _ Row Mapped).
Qed.
Local Opaque C.pending.
Lemma edge_equations p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 List.Forall (selected_edge_equation choices phase [::] (V.view_types view)
   (L.lane_store view)) (invalid_edges p).
Proof.
 move=> Member. apply List.Forall_forall. move=> edge InEdge.
 have Pending := edge_pending p edge Member InEdge.
 destruct edge; cbn [selected_edge_equation edge_statement] in Pending |- *.
 - exact (V.view_nodes view _ _ Pending).
 - exact (V.view_connections view _ _ Pending).
 - exact (V.view_nodes view _ _ Pending).
Qed.
Lemma edge_types p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 List.Forall (selected_edge_types (V.view_types view)) (invalid_edges p).
Proof.
 move=> Member. have [Out [Mux [Active [Hold Now]]]] := T.lane_types p view Member.
 apply List.Forall_forall. move=> edge InEdge.
 cbn [invalid_edges List.In] in InEdge.
 repeat destruct InEdge as [Equal|InEdge]; try contradiction; subst edge;
 cbn [selected_edge_types]; tauto.
Qed.
(* This theorem concerns the combinational architectural next output only.
   No reset, instruction encoding, privilege, or DUT/reference equality premise. *)
Theorem lane_invalid_port p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 Store.acc (9772%num) (L.lane_store view) = [::false] ->
 Store.acc (M.next_output p) (L.lane_store view) =
 C.fit (Fuint 64) (Store.acc (M.current_register p) (L.lane_store view)).
Proof.
 move=> Member Invalid. have [ValidID _] := controls p Member.
 have Ready : List.Forall (edge_ready choices phase [::] (V.view_types view)
   (L.lane_store view)) (invalid_edges p).
 { apply selected_path_ready_from_facts.
   - exact (edge_types p view Member).
   - exact (edge_equations p view Member).
   - apply List.Forall_forall. move=> edge InEdge.
     cbn [invalid_edges List.In] in InEdge.
     repeat destruct InEdge as [Equal|InEdge]; try contradiction; subst edge;
     cbn [selected_edge_condition F.formal_value_at]; try exact I.
     by rewrite ValidID Invalid. }
 have Connected : path_connected (M.next_output p) (M.current_register p) (invalid_edges p).
 { cbn [invalid_edges path_connected edge_sink edge_source]; repeat split; reflexivity. }
 exact (selected_path_value choices phase [::] (V.view_types view) (L.lane_store view)
   _ _ (M.current_register p) Ready Connected).
Qed.
Lemma lane_zero p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 TE.vtyp (M.zero_node p) (V.view_types view) = Fuint 64 /\
 Store.acc (M.zero_node p) (L.lane_store view) = nseq 64 false.
Proof.
 move=> Member. apply (ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.reference_zero_node view).
 apply type_source_snode_pending. apply (A.lane_statement_member p _ Member).
 unfold A.lane_statements. apply List.in_or_app. left. right. right. left. reflexivity.
Qed.
(* Physical next register storage additionally observes the reset mux. *)
Theorem lane_invalid_next p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 Store.acc (9772%num) (L.lane_store view) = [::false] ->
 is_zero (Store.acc (8902%num) (L.lane_store view)) = true ->
 Store.acc (M.current_register p) (C.next_registers (V.view_state view)) =
 C.fit (Fuint 64) (Store.acc (M.current_register p) (L.lane_store view)).
Proof.
 move=> Member Invalid Reset.
 have [_ ResetID] := controls p Member.
 have [ZeroType _] := lane_zero p view Member.
 have [PortType _] := T.lane_types p view Member.
 have Port := lane_invalid_port p view Member Invalid.
 have [word [Driver Next]] := ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_next_driver p choices phase previous inputs states view Member.
 rewrite (F.invalid_free_value (A.lane_driver p) choices phase [::]
   (F.ConnectionBody (M.current_register p)) (L.lane_store view) (V.view_types view)
   Logic.eq_refl) in Driver.
 have Word := Some_inj Driver. rewrite -Word in Next.
 unfold A.lane_driver in Next.
 rewrite (P.value_mux64 (@Eref VarOrder.T (M.lane_reset p))
   (@Eref VarOrder.T (M.zero_node p)) (@Eref VarOrder.T (M.next_output p))
   (L.lane_store view) (V.view_types view) ZeroType PortType) in Next.
 rewrite !P.value_ref ResetID Reset Port P.fit_idempotent in Next.
 exact Next.
Qed.
Theorem lane_invalid_next_exact p choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)
 (after:V.edge_view choices p1 s0 i1 s1) : List.In p M.lanes ->
 Store.acc (9772%num) (L.lane_store after) = [::false] ->
 is_zero (Store.acc (8902%num) (L.lane_store after)) = true ->
 Store.acc (M.current_register p) (C.next_registers (V.view_state after)) =
 Store.acc (M.current_register p) (L.lane_store after).
Proof.
 move=> Member Invalid Reset.
 rewrite (lane_invalid_next p after Member Invalid Reset).
 apply P.fit_at_width.
 exact (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_width p choices p0 p1 older i0 s0 i1 s1 before after Member).
Qed.
Theorem lane_invalid_three_views p choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) : List.In p M.lanes ->
 Store.acc (9772%num) (L.lane_store v1) = [::false] ->
 is_zero (Store.acc (8902%num) (L.lane_store v1)) = true ->
 Store.acc (M.current_register p) (L.lane_store v2) =
 Store.acc (M.current_register p) (L.lane_store v1).
Proof.
 move=> Member Invalid Reset.
 rewrite (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views p choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Member).
 exact (lane_invalid_next_exact p choices p0 p1 older i0 s0 i1 s1 v0 v1 Member Invalid Reset).
Qed.
Print Assumptions lane_invalid_port.
Print Assumptions lane_invalid_next.
Print Assumptions lane_invalid_three_views.
End ReferenceRFSharedInvalidHold.
