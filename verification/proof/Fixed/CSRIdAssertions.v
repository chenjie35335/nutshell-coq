From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import UpdatedStatic CSRIdHistory CSRIdPredicates.

Local Opaque lo_module_0_stmts.

Theorem lo_assert_backend_wbu_checker_checker_assert_47_40_from_run : forall choices inputs result,
 generated_lo_run choices inputs = Some result ->
 lo_assert_backend_wbu_checker_checker_assert_47_40 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run.
 have [state [Root [_ [H0 [H1 [H2 H3]]]]]] :=
    CSRIdHistory.CSRIdHistory.run choices inputs result Run.
 unfold lo_assert_backend_wbu_checker_checker_assert_47_40.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 40 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_40_enable lo_assert_40_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10016%num)
    CSRIdPredicates.CSRIdPredicates.type_10016).
 - change (Some (Store.acc (10016%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.

Theorem lo_assert_backend_wbu_checker_checker_assert_47_40_valid : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_47_40 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof. move=> choices inputs result Run _. exact (lo_assert_backend_wbu_checker_checker_assert_47_40_from_run choices inputs result Run). Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_47_40_valid.

Theorem lo_assert_backend_wbu_checker_checker_assert_46_41_from_run : forall choices inputs result,
 generated_lo_run choices inputs = Some result ->
 lo_assert_backend_wbu_checker_checker_assert_46_41 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run.
 have [state [Root [_ [H0 [H1 [H2 H3]]]]]] :=
    CSRIdHistory.CSRIdHistory.run choices inputs result Run.
 unfold lo_assert_backend_wbu_checker_checker_assert_46_41.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 41 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_41_enable lo_assert_41_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10018%num)
    CSRIdPredicates.CSRIdPredicates.type_10018).
 - change (Some (Store.acc (10018%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.

Theorem lo_assert_backend_wbu_checker_checker_assert_46_41_valid : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_46_41 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof. move=> choices inputs result Run _. exact (lo_assert_backend_wbu_checker_checker_assert_46_41_from_run choices inputs result Run). Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_46_41_valid.

Theorem lo_assert_backend_wbu_checker_checker_assert_45_42_from_run : forall choices inputs result,
 generated_lo_run choices inputs = Some result ->
 lo_assert_backend_wbu_checker_checker_assert_45_42 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run.
 have [state [Root [_ [H0 [H1 [H2 H3]]]]]] :=
    CSRIdHistory.CSRIdHistory.run choices inputs result Run.
 unfold lo_assert_backend_wbu_checker_checker_assert_45_42.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 42 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_42_enable lo_assert_42_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10020%num)
    CSRIdPredicates.CSRIdPredicates.type_10020).
 - change (Some (Store.acc (10020%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H2.
Qed.

Theorem lo_assert_backend_wbu_checker_checker_assert_45_42_valid : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_45_42 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof. move=> choices inputs result Run _. exact (lo_assert_backend_wbu_checker_checker_assert_45_42_from_run choices inputs result Run). Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_45_42_valid.

Theorem lo_assert_backend_wbu_checker_checker_assert_44_43_from_run : forall choices inputs result,
 generated_lo_run choices inputs = Some result ->
 lo_assert_backend_wbu_checker_checker_assert_44_43 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run.
 have [state [Root [_ [H0 [H1 [H2 H3]]]]]] :=
    CSRIdHistory.CSRIdHistory.run choices inputs result Run.
 unfold lo_assert_backend_wbu_checker_checker_assert_44_43.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 43 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_43_enable lo_assert_43_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10022%num)
    CSRIdPredicates.CSRIdPredicates.type_10022).
 - change (Some (Store.acc (10022%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.

Theorem lo_assert_backend_wbu_checker_checker_assert_44_43_valid : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_44_43 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof. move=> choices inputs result Run _. exact (lo_assert_backend_wbu_checker_checker_assert_44_43_from_run choices inputs result Run). Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_44_43_valid.


(* Joint discharge uses the successful generated execution alone. *)
Theorem four_from_run choices inputs result :
 generated_lo_run choices inputs = Some result ->
 lo_assert_backend_wbu_checker_checker_assert_47_40 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result) /\
 lo_assert_backend_wbu_checker_checker_assert_46_41 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result) /\
 lo_assert_backend_wbu_checker_checker_assert_45_42 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result) /\
 lo_assert_backend_wbu_checker_checker_assert_44_43 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> Run.
 split; first exact (lo_assert_backend_wbu_checker_checker_assert_47_40_from_run choices inputs result Run).
 split; first exact (lo_assert_backend_wbu_checker_checker_assert_46_41_from_run choices inputs result Run).
 split; first exact (lo_assert_backend_wbu_checker_checker_assert_45_42_from_run choices inputs result Run).
 exact (lo_assert_backend_wbu_checker_checker_assert_44_43_from_run choices inputs result Run).
Qed.
Print Assumptions four_from_run.
