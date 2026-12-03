From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoFormalNodeEquations.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership DUTAdd64Cone OriginalALUAssertion
 ActualFlatEdgeView LoSelectedPath LoSelectedPathFacts ReferenceRFHoldPaths ReferenceRFHoldTypesView
 ReferenceRFHoldTypes ReferenceRFHoldExtraView ReferenceOutputConditions ReferenceDecodeFlowView ReferenceAddRDView.
Lemma reference_x2_hold_positions_bounded : all (fun i => i < size lo_module_0_stmts) reference_x2_hold_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_x2_hold_pending_filter : all x0_pending_filter (map edge_statement reference_x2_hold_edges) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma reference_x2_hold_edge_pending edge : List.In edge reference_x2_hold_edges -> List.In (edge_statement edge) (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member.
 have Mapped : List.In (edge_statement edge) (map edge_statement reference_x2_hold_edges) := List.in_map edge_statement _ _ Member.
 have Actual : List.In (edge_statement edge) lo_module_0_stmts.
 { rewrite reference_x2_hold_actual_ast in Mapped.
 apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts reference_x2_hold_positions).
 - move=> i Position. exact (OX_N.all_list_member _ _ _ _ reference_x2_hold_positions_bounded Position).
 - exact Mapped. }
 unfold OX_C.pending. apply List.filter_In. split; first exact Actual.
 exact (OX_N.all_list_member _ _ _ _ reference_x2_hold_pending_filter Mapped).
Qed.
Local Transparent lo_module_0_stmts OX_C.reg_ids.
Lemma reference_x3_hold_positions_bounded : all (fun i => i < size lo_module_0_stmts) reference_x3_hold_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_x3_hold_pending_filter : all x0_pending_filter (map edge_statement reference_x3_hold_edges) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma reference_x3_hold_edge_pending edge : List.In edge reference_x3_hold_edges -> List.In (edge_statement edge) (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member.
 have Mapped : List.In (edge_statement edge) (map edge_statement reference_x3_hold_edges) := List.in_map edge_statement _ _ Member.
 have Actual : List.In (edge_statement edge) lo_module_0_stmts.
 { rewrite reference_x3_hold_actual_ast in Mapped.
 apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts reference_x3_hold_positions).
 - move=> i Position. exact (OX_N.all_list_member _ _ _ _ reference_x3_hold_positions_bounded Position).
 - exact Mapped. }
 unfold OX_C.pending. apply List.filter_In. split; first exact Actual.
 exact (OX_N.all_list_member _ _ _ _ reference_x3_hold_pending_filter Mapped).
Qed.
Local Opaque lo_module_0_stmts OX_C.pending OX_C.reg_ids.
Theorem reference_x2_hold_equations_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) reference_x2_hold_edges.
Proof.
 apply List.Forall_forall. move=> edge Member. have Pending := reference_x2_hold_edge_pending edge Member.
 destruct edge; cbn [selected_edge_equation edge_statement] in Pending |- *.
 - exact (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact (ActualFlatEdgeView.ActualFlatEdgeView.view_connections view _ _ Pending).
 - exact (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem reference_x2_hold_types_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_types (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) reference_x2_hold_edges.
Proof.
 apply List.Forall_forall. move=> edge Member.
 cbn [reference_x2_hold_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_types]; repeat split;
 apply (reference_hold_types_in_view choices phase previous sample states view);
 apply OX_N.mem_to_list_in; vm_compute; reflexivity.
Qed.
Theorem reference_x2_hold_conditions_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (14936%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true] ->
 List.Forall (selected_edge_condition choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) reference_x2_hold_edges.
Proof.
 move=> Instruction Valid.
 have Guards := reference_output_guards_in_view choices phase previous sample states view Instruction Valid.
 have Extra := reference_hold_extra_in_view choices phase previous sample states view.
 have [RDType RDValue] := reference_add_rd_in_view choices phase previous sample states view Instruction Valid.
 apply List.Forall_forall. move=> edge Member.
 cbn [reference_x2_hold_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_condition DAF.formal_value_at DAL.type_of_fexpr]; try exact I.
 all: try solve [apply f_equal; apply Guards; unfold reference_output_guard_values; repeat (first [left; reflexivity | right])].
 all: try solve [apply f_equal; match goal with |- Store.acc ?id _ = _ => exact (proj2 (Extra id Instruction Valid ltac:(repeat (first [left; reflexivity | right])))) end].
 all: rewrite RDType RDValue; reflexivity.
Qed.
Print Assumptions reference_x2_hold_conditions_in_view.
Theorem reference_x3_hold_equations_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_equation choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) reference_x3_hold_edges.
Proof.
 apply List.Forall_forall. move=> edge Member. have Pending := reference_x3_hold_edge_pending edge Member.
 destruct edge; cbn [selected_edge_equation edge_statement] in Pending |- *.
 - exact (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
 - exact (ActualFlatEdgeView.ActualFlatEdgeView.view_connections view _ _ Pending).
 - exact (ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Pending).
Qed.
Theorem reference_x3_hold_types_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_types (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)) reference_x3_hold_edges.
Proof.
 apply List.Forall_forall. move=> edge Member.
 cbn [reference_x3_hold_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_types]; repeat split;
 apply (reference_hold_types_in_view choices phase previous sample states view);
 apply OX_N.mem_to_list_in; vm_compute; reflexivity.
Qed.
Theorem reference_x3_hold_conditions_in_view choices phase previous sample states
 (view:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous sample states) :
 Store.acc (14936%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = from_nat 32 3211443 ->
 Store.acc (9772%num) (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) = [::true] ->
 List.Forall (selected_edge_condition choices phase [::] (ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (OX_C.current_values (ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) reference_x3_hold_edges.
Proof.
 move=> Instruction Valid.
 have Guards := reference_output_guards_in_view choices phase previous sample states view Instruction Valid.
 have Extra := reference_hold_extra_in_view choices phase previous sample states view.
 have [RDType RDValue] := reference_add_rd_in_view choices phase previous sample states view Instruction Valid.
 apply List.Forall_forall. move=> edge Member.
 cbn [reference_x3_hold_edges List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst edge;
 cbn [selected_edge_condition DAF.formal_value_at DAL.type_of_fexpr]; try exact I.
 all: try solve [apply f_equal; apply Guards; unfold reference_output_guard_values; repeat (first [left; reflexivity | right])].
 all: try solve [apply f_equal; match goal with |- Store.acc ?id _ = _ => exact (proj2 (Extra id Instruction Valid ltac:(repeat (first [left; reflexivity | right])))) end].
 all: rewrite RDType RDValue; reflexivity.
Qed.
Print Assumptions reference_x3_hold_conditions_in_view.
