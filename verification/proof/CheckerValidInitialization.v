From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel RFInitializationBase CommitRegisterBindings
 ActualFlatEdgeView ActualRegisterLane GeneralCommitObservation.
Module CheckerValidInitialization.






Local Opaque lo_module_0_stmts firrtl.LoCircuit.LoCircuit.pending firrtl.LoCircuit.LoCircuit.reg_ids firrtl.LoCircuit.LoCircuit.type_env.
(* The evaluator recognizes inactive self-reset declarations and initializes
   them to zero. This is not an assumption about the external reset input. *)
Theorem initial_checker_valid_zero choices inputs states :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs true = Some states ->
 exists state, firrtl.LoCircuit.LoCircuit.state_at [::] states = Some state /\
 Store.acc (8388%num) (firrtl.LoCircuit.LoCircuit.current_values state) = [::false] /\
 Store.acc (8388%num) (firrtl.LoCircuit.LoCircuit.next_registers state) = [::false].
Proof.
 move=> Run.
 exact (RFInitializationBase.RFInitializationBase.initial_evaluation_register_zero
   choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] inputs states
   lo_module_0_ports lo_module_0_stmts (8388%num) 1 (7923%num)
   NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_suffix Logic.eq_refl
   NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_split NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_after NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_pending_frame Run).
Qed.
Theorem first_edge_checker_valid_zero choices initial_inputs initial phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 Store.acc (8388%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false].
Proof.
 move=> Initialize.
 have [state [Root [_ Next]]] := initial_checker_valid_zero choices initial_inputs initial Initialize.
 have Carry := NutProof.ActualRegisterLane.ActualRegisterLane.lane_current_carry view (8388%num) 1 (7923%num)
   NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_prefix NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_suffix state Root NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_split
   NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_decl_after NutProof.CommitRegisterBindings.CommitRegisterBindings.commit_pending_frame.
 exact (Logic.eq_trans Carry Next).
Qed.
Theorem first_edge_reference_valid_zero choices initial_inputs initial phase inputs states
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase initial inputs states) :
 firrtl.LoFormalCircuit.LoFormalCircuit.eval_module choices firrtl.LoFormalExpr.LoFormalExpr.Initial 1 [::lo_module_0] (0%num) [::] [::] initial_inputs true = Some initial ->
 Store.acc (9772%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) = [::false].
Proof.
 move=> Initialize.
 exact (reference_valid_from_commit_register_boolean choices phase initial inputs states false view
   (first_edge_checker_valid_zero choices initial_inputs initial phase inputs states view Initialize)).
Qed.
Print Assumptions initial_checker_valid_zero.
Print Assumptions first_edge_checker_valid_zero.
Print Assumptions first_edge_reference_valid_zero.
End CheckerValidInitialization.
