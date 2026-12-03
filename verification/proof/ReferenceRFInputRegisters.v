From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64Membership ActualFlatEdgeView WBUALUWireFacts TypeFlowCertificates ReferenceAddPathTypes ReferenceAddPathFrontier.
Definition reference_rf_inputs_connections : seq OX_C.stmt :=
 [::lo_module_0_stmt_54612;lo_module_0_stmt_54613].
Definition reference_rf_inputs_connection_positions : seq nat := [::54612;54613].
Lemma reference_rf_inputs_connection_slice :
 map (nth (@Sskip VarOrder.T) lo_module_0_stmts) reference_rf_inputs_connection_positions = reference_rf_inputs_connections.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_rf_inputs_connection_bounds : all (fun i => i < size lo_module_0_stmts) reference_rf_inputs_connection_positions = true.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_rf_inputs_connection_filter : all x0_pending_filter reference_rf_inputs_connections = true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts OX_C.reg_ids.
Lemma reference_rf_inputs_connection_member st : List.In st reference_rf_inputs_connections -> List.In st lo_module_0_stmts.
Proof.
 rewrite <- reference_rf_inputs_connection_slice. apply selected_nth_member. intros i Member.
 exact (OX_N.all_list_member _ _ _ _ reference_rf_inputs_connection_bounds Member).
Qed.
Lemma reference_rf_inputs_connection_pending st : List.In st reference_rf_inputs_connections -> List.In st (OX_C.pending lo_module_0_stmts).
Proof.
 move=> Member. unfold OX_C.pending. apply List.filter_In. split; first exact (reference_rf_inputs_connection_member _ Member).
 exact (OX_N.all_list_member _ _ _ _ reference_rf_inputs_connection_filter Member).
Qed.
Print Assumptions reference_rf_inputs_connection_pending.

Module RI := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem reference_rf_input_9760_in_view choices phase previous sample states
 (view:RI.edge_view choices phase previous sample states) :
 Store.acc (9760%num) (RI.C.current_values (RI.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9759%num) (RI.C.current_values (RI.view_state view))).
Proof.
 apply (wbu_uint64_connection choices phase [::] (RI.view_types view)).
 - apply (RI.view_connections view).
   apply (reference_rf_inputs_connection_pending lo_module_0_stmt_54612).
   unfold reference_rf_inputs_connections; repeat (first [left; reflexivity|right]).
 - have Types := reference_add_frontier_types_in_view choices phase previous sample states view.
   apply (proj1 (List.Forall_forall _ _) Types (9760%num,Fuint 64)).
   unfold reference_add_type_frontier; repeat (first [left; reflexivity|right]).
Qed.
Print Assumptions reference_rf_input_9760_in_view.
Theorem reference_rf_input_9758_in_view choices phase previous sample states
 (view:RI.edge_view choices phase previous sample states) :
 Store.acc (9758%num) (RI.C.current_values (RI.view_state view)) =
 DAC.fit (Fuint 64) (Store.acc (9757%num) (RI.C.current_values (RI.view_state view))).
Proof.
 apply (wbu_uint64_connection choices phase [::] (RI.view_types view)).
 - apply (RI.view_connections view).
   apply (reference_rf_inputs_connection_pending lo_module_0_stmt_54613).
   unfold reference_rf_inputs_connections; repeat (first [left; reflexivity|right]).
 - have Types := reference_add_frontier_types_in_view choices phase previous sample states view.
   apply (proj1 (List.Forall_forall _ _) Types (9758%num,Fuint 64)).
   unfold reference_add_type_frontier; repeat (first [left; reflexivity|right]).
Qed.
Print Assumptions reference_rf_input_9758_in_view.
