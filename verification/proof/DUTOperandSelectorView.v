From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import TypeFlowCertificates DUTOperandSelectors DUTISUOperandNodes DUTISUOperandView DUTISUOperandTypes DUTISUOperandFrontier ActualFlatEdgeView.

Definition selector_flag_targets : seq VarOrder.T := [::46007%num;46181%num;46006%num;46130%num].
Lemma selector_flag_type_certificate :
 check_type_targets selector_flag_targets (Fuint 1)
 (propagate_node_types dut_isu_operand_type_nodes (frontier_type_table dut_isu_operand_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma selector_nodes_in_cone st : List.In st dut_operand_selector_nodes -> List.In st dut_isu_operand_statements.
Proof.
 cbn[dut_operand_selector_nodes List.In]. move=> Member.
 repeat destruct Member as [Equal|Member]; try contradiction; subst st;
 cbn[dut_isu_operand_statements List.In]; tauto.
Qed.
Theorem selector_equations_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 List.Forall (NutProof.ValueFlowCertificates.ValueFlowCertificates.actual_node_equation choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))) dut_operand_selector_nodes.
Proof.
 have Equations := dut_isu_operand_view_equations choices phase previous inputs states view.
 apply List.Forall_forall. move=> st Member.
 exact (proj1 (List.Forall_forall _ _) Equations st (selector_nodes_in_cone st Member)).
Qed.
Theorem selector_flag_types_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier selector_flag_targets -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 1.
Proof.
 apply (checked_type_targets_sound dut_isu_operand_type_frontier dut_isu_operand_type_nodes selector_flag_targets (Fuint 1) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (isu_operand_frontier_types_in_view choices phase previous inputs states view).
 - apply (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) dut_isu_operand_type_nodes).
 exact (dut_isu_operand_view_equations choices phase previous inputs states view).
 - exact selector_flag_type_certificate.
Qed.
Print Assumptions selector_equations_in_view.
Print Assumptions selector_flag_types_in_view.
