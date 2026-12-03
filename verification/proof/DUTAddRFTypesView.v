From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import TypeFlowCertificates DUTISUOperandTypes DUTISUOperandView
 DUTISUOperandFrontier ActualFlatEdgeView LoSelectedPath LoSelectedPathFacts
 ReferenceAddPathEdgeTypes DUTAddRFPaths.
Module OT := ActualFlatEdgeView.ActualFlatEdgeView.
Definition dut_rf_edges := dut_add_rf2_edges ++ dut_add_rf3_edges.
Definition dut_rf_type_targets := flatten (map selected_edge_type_identifiers dut_rf_edges).
Lemma dut_rf_type_certificate :
 check_type_targets dut_rf_type_targets (Fuint 64)
 (propagate_node_types dut_isu_operand_type_nodes (frontier_type_table dut_isu_operand_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma dut_rf_type_coverage :
 all (fun edge => all (fun identifier => identifier \in dut_rf_type_targets)
 (selected_edge_type_identifiers edge)) dut_rf_edges = true.
Proof. vm_compute. reflexivity. Qed.
Theorem dut_rf_types_in_view choices phase previous sample states
 (view:OT.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_types (OT.view_types view)) dut_rf_edges.
Proof.
 apply (covered_selected_edges_types (OT.view_types view) dut_rf_type_targets dut_rf_edges).
 - exact dut_rf_type_coverage.
 - apply (checked_type_targets_sound dut_isu_operand_type_frontier dut_isu_operand_type_nodes
 dut_rf_type_targets (Fuint 64) (OT.view_types view)).
   + exact (isu_operand_frontier_types_in_view choices phase previous sample states view).
   + apply (formal_node_equations_give_type_equations choices phase [::] (OT.view_types view)
     (OT.C.current_values (OT.view_state view)) dut_isu_operand_type_nodes).
     exact (dut_isu_operand_view_equations choices phase previous sample states view).
   + exact dut_rf_type_certificate.
Qed.
Print Assumptions dut_rf_types_in_view.
