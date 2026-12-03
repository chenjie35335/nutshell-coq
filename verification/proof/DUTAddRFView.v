From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Membership
 LoSelectedPath LoSelectedPathFacts DUTAddRFPaths ActualFlatEdgeView.
Module OV := ActualFlatEdgeView.ActualFlatEdgeView.
Lemma dut_rf2_positions_bounded :
 all (fun i => i < size lo_module_0_stmts) dut_add_rf2_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_rf2_pending_filter :
 all x0_pending_filter (map edge_statement dut_add_rf2_edges) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma dut_rf2_edge_pending edge :
 List.In edge dut_add_rf2_edges ->
 List.In (edge_statement edge) (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member.
 have Mapped : List.In (edge_statement edge) (map edge_statement dut_add_rf2_edges).
 { exact (List.in_map edge_statement _ _ Member). }
 have Actual : List.In (edge_statement edge) lo_module_0_stmts.
 { rewrite dut_add_rf2_actual_ast in Mapped.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts dut_add_rf2_positions).
   - move=> i Position. exact (OX_N.all_list_member _ _ _ _ dut_rf2_positions_bounded Position).
   - exact Mapped. }
 unfold OX_C.pending. apply List.filter_In. split; first exact Actual.
 exact (OX_N.all_list_member _ _ _ _ dut_rf2_pending_filter Mapped).
Qed.
Print Assumptions dut_rf2_edge_pending.
Theorem dut_rf2_view_equations choices phase previous sample states
 (view:OV.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_equation choices phase [::] (OV.view_types view)
 (OV.C.current_values (OV.view_state view))) dut_add_rf2_edges.
Proof.
 apply List.Forall_forall. move=> edge Member.
 have Pending := dut_rf2_edge_pending edge Member.
 destruct edge as [sink source|sink source|sink cond lhs rhs selected];
 cbn [selected_edge_equation edge_statement] in Pending |- *.
 - exact (@OV.view_nodes choices phase previous sample states view _ _ Pending).
 - exact (@OV.view_connections choices phase previous sample states view _ _ Pending).
 - exact (@OV.view_nodes choices phase previous sample states view _ _ Pending).
Qed.
Print Assumptions dut_rf2_view_equations.
Lemma dut_rf3_positions_bounded :
 all (fun i => i < size lo_module_0_stmts) dut_add_rf3_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_rf3_pending_filter :
 all x0_pending_filter (map edge_statement dut_add_rf3_edges) = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma dut_rf3_edge_pending edge :
 List.In edge dut_add_rf3_edges ->
 List.In (edge_statement edge) (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member.
 have Mapped : List.In (edge_statement edge) (map edge_statement dut_add_rf3_edges).
 { exact (List.in_map edge_statement _ _ Member). }
 have Actual : List.In (edge_statement edge) lo_module_0_stmts.
 { rewrite dut_add_rf3_actual_ast in Mapped.
   apply (selected_nth_member (@Sskip VarOrder.T) lo_module_0_stmts dut_add_rf3_positions).
   - move=> i Position. exact (OX_N.all_list_member _ _ _ _ dut_rf3_positions_bounded Position).
   - exact Mapped. }
 unfold OX_C.pending. apply List.filter_In. split; first exact Actual.
 exact (OX_N.all_list_member _ _ _ _ dut_rf3_pending_filter Mapped).
Qed.
Print Assumptions dut_rf3_edge_pending.
Theorem dut_rf3_view_equations choices phase previous sample states
 (view:OV.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_equation choices phase [::] (OV.view_types view)
 (OV.C.current_values (OV.view_state view))) dut_add_rf3_edges.
Proof.
 apply List.Forall_forall. move=> edge Member.
 have Pending := dut_rf3_edge_pending edge Member.
 destruct edge as [sink source|sink source|sink cond lhs rhs selected];
 cbn [selected_edge_equation edge_statement] in Pending |- *.
 - exact (@OV.view_nodes choices phase previous sample states view _ _ Pending).
 - exact (@OV.view_connections choices phase previous sample states view _ _ Pending).
 - exact (@OV.view_nodes choices phase previous sample states view _ _ Pending).
Qed.
Print Assumptions dut_rf3_view_equations.
