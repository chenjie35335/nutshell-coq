From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 LoSelectedPath LoSelectedPathFacts ReferenceRFSharedInvalidHold.
Module ReferenceRFSharedValidSelect.
Module M := ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.
Module A := ReferenceRFSharedASTCertificates.ReferenceRFSharedASTCertificates.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Definition valid_edges p : seq selected_edge := [::
 RefConnection (M.next_output p) (M.next_alias_node p);
 RefNode (M.next_alias_node p) (M.valid_mux_node p);
 MuxNode (M.valid_mux_node p) (@Eref VarOrder.T (M.valid_signal p))
   (M.active_value_node p) (M.hold_value_node p) true].
Local Opaque lo_module_0_stmts C.pending C.reg_ids C.type_env TE.vtyp M.lanes.
Lemma edge_equations p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 List.Forall (selected_edge_equation choices phase [::] (V.view_types view)
   (L.lane_store view)) (valid_edges p).
Proof.
 move=> Member.
 have Facts := ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.edge_equations p view Member.
 inversion Facts as [|a l E1 T1].
 inversion T1 as [|b m E2 T2].
 inversion T2 as [|c n E3 T3].
 unfold valid_edges. constructor; first exact E1.
 constructor; first exact E2.
 constructor; first exact E3.
 constructor.
Qed.
Lemma edge_types p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 List.Forall (selected_edge_types (V.view_types view)) (valid_edges p).
Proof.
 move=> Member.
 have [Out [Mux [Active [Hold Now]]]] :=
   ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.lane_types p view Member.
 apply List.Forall_forall. move=> edge InEdge.
 cbn [valid_edges List.In] in InEdge.
 repeat destruct InEdge as [Equal|InEdge]; try contradiction; subst edge;
 cbn [selected_edge_types]; tauto.
Qed.
(* Select only the actual active value. Its ISA write effect remains a
   separate obligation; this theorem does not assume that effect is correct. *)
Theorem lane_valid_port p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 Store.acc (9772%num) (L.lane_store view) = [::true] ->
 Store.acc (M.next_output p) (L.lane_store view) =
 C.fit (Fuint 64) (Store.acc (M.active_value_node p) (L.lane_store view)).
Proof.
 move=> Member Valid.
 have [ValidID _] := ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.controls p Member.
 have Ready : List.Forall (edge_ready choices phase [::] (V.view_types view)
   (L.lane_store view)) (valid_edges p).
 { apply selected_path_ready_from_facts.
   - exact (edge_types p view Member).
   - exact (edge_equations p view Member).
   - apply List.Forall_forall. move=> edge InEdge.
     cbn [valid_edges List.In] in InEdge.
     repeat destruct InEdge as [Equal|InEdge]; try contradiction; subst edge;
     cbn [selected_edge_condition F.formal_value_at]; try exact I.
     by rewrite ValidID Valid. }
 have Connected : path_connected (M.next_output p) (M.active_value_node p) (valid_edges p).
 { cbn [valid_edges path_connected edge_sink edge_source]; repeat split; reflexivity. }
 exact (selected_path_value choices phase [::] (V.view_types view) (L.lane_store view)
   _ _ (M.active_value_node p) Ready Connected).
Qed.
Theorem lane_valid_next p {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) : List.In p M.lanes ->
 Store.acc (9772%num) (L.lane_store view) = [::true] ->
 is_zero (Store.acc (8902%num) (L.lane_store view)) = true ->
 Store.acc (M.current_register p) (C.next_registers (V.view_state view)) =
 C.fit (Fuint 64) (Store.acc (M.active_value_node p) (L.lane_store view)).
Proof.
 move=> Member Valid Reset.
 have [_ ResetID] := ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.controls p Member.
 have [ZeroType _] := ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.lane_zero p view Member.
 have [PortType _] := ReferenceRFSharedTypeCertificates.ReferenceRFSharedTypeCertificates.lane_types p view Member.
 have Port := lane_valid_port p view Member Valid.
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
Theorem lane_valid_two_views p choices p0 p1 older i0 s0 i1 s1
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1) : List.In p M.lanes ->
 Store.acc (9772%num) (L.lane_store v0) = [::true] ->
 is_zero (Store.acc (8902%num) (L.lane_store v0)) = true ->
 Store.acc (M.current_register p) (L.lane_store v1) =
 C.fit (Fuint 64) (Store.acc (M.active_value_node p) (L.lane_store v0)).
Proof.
 move=> Member Valid Reset.
 rewrite (ReferenceRFSharedRegisterView.ReferenceRFSharedRegisterView.lane_current_two_views
   p choices p0 p1 older i0 s0 i1 s1 v0 v1 Member).
 exact (lane_valid_next p v0 Member Valid Reset).
Qed.
Theorem lane_valid_three_views p choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) : List.In p M.lanes ->
 Store.acc (9772%num) (L.lane_store v1) = [::true] ->
 is_zero (Store.acc (8902%num) (L.lane_store v1)) = true ->
 Store.acc (M.current_register p) (L.lane_store v2) =
 C.fit (Fuint 64) (Store.acc (M.active_value_node p) (L.lane_store v1)).
Proof.
 move=> Member Valid Reset.
 exact (lane_valid_two_views p choices p1 p2 s0 i1 s1 i2 s2 v1 v2 Member Valid Reset).
Qed.
Print Assumptions lane_valid_port.
Print Assumptions lane_valid_next.
Print Assumptions lane_valid_two_views.
Print Assumptions lane_valid_three_views.
End ReferenceRFSharedValidSelect.
