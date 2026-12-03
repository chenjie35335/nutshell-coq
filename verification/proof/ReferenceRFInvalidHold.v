From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion
 ActualFlatEdgeView LoSelectedPath LoSelectedPathFacts ReferenceRFHoldPaths
 ReferenceRFHoldPathView ReferenceRFHoldTypesView ReferenceRFHoldTypes
 ReferenceRFRegisterContracts ReferenceRFHoldCycles ALUWritebackPipelineContracts.

(* Only the valid mux changes selection; its underlying circuit statement
   and operand types are independent of this proof-path annotation. *)
Definition invalid_hold_existing_edge e := match e with
 | MuxNode sink cond lhs rhs _ => MuxNode sink cond lhs rhs true
 | _ => e end.
Lemma invalid_hold_same_statement e :
 edge_statement e = edge_statement (invalid_hold_existing_edge e).
Proof. destruct e; reflexivity. Qed.

Definition reference_x2_invalid_edges : seq selected_edge := [::
 RefConnection (9910%num) (10236%num);
 RefNode (10236%num) (14611%num);
 MuxNode (14611%num) (@Eref VarOrder.T (9772%num)) (14780%num) (14779%num) false;
 RefNode (14779%num) (9760%num);
 RefConnection (9760%num) (9759%num)].
Lemma reference_x2_invalid_member e : List.In e reference_x2_invalid_edges ->
 List.In (invalid_hold_existing_edge e) reference_x2_hold_edges.
Proof.
 cbn [reference_x2_invalid_edges List.In].
 move=> Member. repeat destruct Member as [Equal|Member]; try contradiction; subst e;
 cbn [invalid_hold_existing_edge reference_x2_hold_edges List.In]; tauto.
Qed.
Theorem reference_x2_invalid_hold_port_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (9772%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false] ->
 Store.acc (9910%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9759%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Invalid.
 have Ready : List.Forall (edge_ready choices phase [::]
  (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
  (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) reference_x2_invalid_edges.
 { apply selected_path_ready_from_facts.
   - apply List.Forall_forall. move=> edge Member.
     have Types := reference_x2_hold_types_in_view choices phase previous sample states view.
     have Old := proj1 (List.Forall_forall _ _) Types _ (reference_x2_invalid_member edge Member).
     destruct edge; exact Old.
   - apply List.Forall_forall. move=> edge Member.
     have Equations := reference_x2_hold_equations_in_view choices phase previous sample states view.
     have Old := proj1 (List.Forall_forall _ _) Equations _ (reference_x2_invalid_member edge Member).
     destruct edge; exact Old.
   - apply List.Forall_forall. move=> edge Member.
     cbn [reference_x2_invalid_edges List.In] in Member.
     repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
     cbn [selected_edge_condition DAF.formal_value_at]; try exact I.
     by rewrite Invalid. }
 have Connected : path_connected (9910%num) (9759%num) reference_x2_invalid_edges.
 { cbn [reference_x2_invalid_edges path_connected edge_sink edge_source]; repeat split; reflexivity. }
 exact (selected_path_value choices phase [::]
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))
   _ _ (9759%num) Ready Connected).
Qed.
Print Assumptions reference_x2_invalid_hold_port_in_view.

Definition reference_x3_invalid_edges : seq selected_edge := [::
 RefConnection (9908%num) (10235%num);
 RefNode (10235%num) (14610%num);
 MuxNode (14610%num) (@Eref VarOrder.T (9772%num)) (14778%num) (14777%num) false;
 RefNode (14777%num) (9758%num);
 RefConnection (9758%num) (9757%num)].
Lemma reference_x3_invalid_member e : List.In e reference_x3_invalid_edges ->
 List.In (invalid_hold_existing_edge e) reference_x3_hold_edges.
Proof.
 cbn [reference_x3_invalid_edges List.In].
 move=> Member. repeat destruct Member as [Equal|Member]; try contradiction; subst e;
 cbn [invalid_hold_existing_edge reference_x3_hold_edges List.In]; tauto.
Qed.
Theorem reference_x3_invalid_hold_port_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (9772%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false] ->
 Store.acc (9908%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9757%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Invalid.
 have Ready : List.Forall (edge_ready choices phase [::]
  (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
  (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) reference_x3_invalid_edges.
 { apply selected_path_ready_from_facts.
   - apply List.Forall_forall. move=> edge Member.
     have Types := reference_x3_hold_types_in_view choices phase previous sample states view.
     have Old := proj1 (List.Forall_forall _ _) Types _ (reference_x3_invalid_member edge Member).
     destruct edge; exact Old.
   - apply List.Forall_forall. move=> edge Member.
     have Equations := reference_x3_hold_equations_in_view choices phase previous sample states view.
     have Old := proj1 (List.Forall_forall _ _) Equations _ (reference_x3_invalid_member edge Member).
     destruct edge; exact Old.
   - apply List.Forall_forall. move=> edge Member.
     cbn [reference_x3_invalid_edges List.In] in Member.
     repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
     cbn [selected_edge_condition DAF.formal_value_at]; try exact I.
     by rewrite Invalid. }
 have Connected : path_connected (9908%num) (9757%num) reference_x3_invalid_edges.
 { cbn [reference_x3_invalid_edges path_connected edge_sink edge_source]; repeat split; reflexivity. }
 exact (selected_path_value choices phase [::]
   (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
   (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))
   _ _ (9757%num) Ready Connected).
Qed.
Print Assumptions reference_x3_invalid_hold_port_in_view.

Theorem reference_invalid_x2_x3_hold_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::false] ->
 is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) = true ->
 Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) /\
 Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))).
Proof.
 move=> Valid Reset.
 have Port2 := reference_x2_invalid_hold_port_in_view choices phase previous sample states view Valid.
 have Port3 := reference_x3_invalid_hold_port_in_view choices phase previous sample states view Valid.
 have Next2 := ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.x2_next_transition view.
 have Next3 := ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.x3_next_transition view.
 rewrite Reset Port2 ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Next2.
 rewrite Reset Port3 ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.uint_fit_idempotent in Next3.
 exact (conj Next2 Next3).
Qed.
Print Assumptions reference_invalid_x2_x3_hold_in_view.
Theorem reference_invalid_x2_x3_hold_two_views choices first_phase phase older first_inputs middle inputs states
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices first_phase older first_inputs middle)
 (after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase middle inputs states) :
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) = [::false] ->
 is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after))) = true ->
 Store.acc (9759%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) /\
 Store.acc (9757%num) (LoCircuit.LoCircuit.next_registers (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)) =
 Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state after)).
Proof.
 move=> Valid Reset.
 have [Next2 Next3] := reference_invalid_x2_x3_hold_in_view choices phase middle inputs states after Valid Reset.
 have [Carry2 Carry3] := ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.reference_rf_current_two_views choices first_phase phase older first_inputs middle inputs states before after.
 have [Width2 Width3] := reference_rf_next_width before.
 have CurrentWidth2 := eq_trans (f_equal size Carry2) Width2.
 have CurrentWidth3 := eq_trans (f_equal size Carry3) Width3.
 have Fit2 := dut_fit_at_width 64 _ CurrentWidth2.
 have Fit3 := dut_fit_at_width 64 _ CurrentWidth3.
 exact (conj (eq_trans Next2 Fit2) (eq_trans Next3 Fit3)).
Qed.
Print Assumptions reference_invalid_x2_x3_hold_two_views.

(* A third actual view turns the exact next-state hold into an observable
   current-state hold. The preceding view supplies the register-width fact. *)
Theorem reference_invalid_x2_x3_hold_three_views choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1)
 (v2:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p2 s1 i2 s2) :
 Store.acc (9772%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) = [::false] ->
 is_zero (Store.acc (8902%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1))) = true ->
 Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)) =
 Store.acc (9759%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)) /\
 Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v2)) =
 Store.acc (9757%num) (LoCircuit.LoCircuit.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state v1)).
Proof.
 move=> Valid Reset.
 have [Hold2 Hold3] := reference_invalid_x2_x3_hold_two_views choices p0 p1 older i0 s0 i1 s1 v0 v1 Valid Reset.
 have [Carry2 Carry3] := ReferenceRFRegisterContracts.ReferenceRFRegisterContracts.reference_rf_current_two_views choices p1 p2 s0 i1 s1 i2 s2 v1 v2.
 exact (conj (eq_trans Carry2 Hold2) (eq_trans Carry3 Hold3)).
Qed.
Print Assumptions reference_invalid_x2_x3_hold_three_views.
