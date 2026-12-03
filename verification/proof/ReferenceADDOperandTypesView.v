From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import TypeFlowCertificates ReferenceAddPathTypes ReferenceAddPathTypeMembers
 ReferenceAddPathFrontier ActualFlatEdgeView LoSelectedPath LoSelectedPathFacts
 ReferenceAddPathEdgeTypes ReferenceADDOperandPaths.
Module OT := ActualFlatEdgeView.ActualFlatEdgeView.
Definition reference_operand_edges := reference_add_operand2_edges ++ reference_add_operand3_edges.
Definition reference_operand_type_targets := flatten (map selected_edge_type_identifiers reference_operand_edges).
Lemma reference_operand_type_certificate :
 check_type_targets reference_operand_type_targets (Fuint 64)
 (propagate_node_types reference_add_type_nodes (frontier_type_table reference_add_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_operand_type_coverage :
 all (fun edge => all (fun identifier => identifier \in reference_operand_type_targets)
 (selected_edge_type_identifiers edge)) reference_operand_edges = true.
Proof. vm_compute. reflexivity. Qed.
Theorem reference_operand_types_in_view choices phase previous sample states
 (view:OT.edge_view choices phase previous sample states) :
 List.Forall (selected_edge_types (OT.view_types view)) reference_operand_edges.
Proof.
 apply (covered_selected_edges_types (OT.view_types view) reference_operand_type_targets reference_operand_edges).
 - exact reference_operand_type_coverage.
 - apply (checked_type_targets_sound reference_add_type_frontier reference_add_type_nodes
 reference_operand_type_targets (Fuint 64) (OT.view_types view)).
   + exact (reference_add_frontier_types_in_view choices phase previous sample states view).
   + apply (formal_node_equations_give_type_equations choices phase [::] (OT.view_types view)
     (OT.C.current_values (OT.view_state view)) reference_add_type_nodes).
     exact (reference_add_type_equations_in_view choices phase previous sample states view).
   + exact reference_operand_type_certificate.
Qed.
Print Assumptions reference_operand_types_in_view.
