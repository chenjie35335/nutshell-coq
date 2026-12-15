From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import TypeFlowCertificates DUTISUOperandTypes DUTISUOperandView DUTISUOperandFrontier ActualFlatEdgeView.

Definition operand_payload_targets : seq VarOrder.T := [::46143%num;46139%num;46138%num;46136%num;46134%num;46137%num;46135%num;46011%num;46005%num;46140%num;46089%num;46088%num;46086%num;46084%num;46087%num;46085%num;46010%num;46004%num;46090%num].
Lemma operand_payload_type_certificate :
 check_type_targets operand_payload_targets (Fuint 64)
 (propagate_node_types dut_isu_operand_type_nodes (frontier_type_table dut_isu_operand_type_frontier)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem operand_payload_types_in_view choices phase previous inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) identifier :
 List.In identifier operand_payload_targets -> TE.vtyp identifier (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view) = Fuint 64.
Proof.
 apply (checked_type_targets_sound dut_isu_operand_type_frontier dut_isu_operand_type_nodes operand_payload_targets (Fuint 64) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)).
 - exact (isu_operand_frontier_types_in_view choices phase previous inputs states view).
 - apply (formal_node_equations_give_type_equations choices phase [::] (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) dut_isu_operand_type_nodes).
 exact (dut_isu_operand_view_equations choices phase previous inputs states view).
 - exact operand_payload_type_certificate.
Qed.
Print Assumptions operand_payload_types_in_view.
