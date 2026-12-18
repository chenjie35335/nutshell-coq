From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import UpdatedStatic CSRPortHistory CSRIdPredicates.

Import CSRIdPredicates.CSRIdPredicates.
Lemma port_type_10012 : abstract_node_types (10012%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9976 : abstract_node_types (9976%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9972 : abstract_node_types (9972%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Lemma port_type_9970 : abstract_node_types (9970%num) lo_module_0_stmts None = Some (Fuint 1).
Proof. vm_compute. reflexivity. Qed.
Local Opaque lo_module_0_stmts.

Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_quiet : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 CSRPortHistory.CSRPortHistory.protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [state [Root [_ [H0 [H1 [H2 H3]]]]]] :=
    CSRPortHistory.CSRPortHistory.run choices inputs result Run Protocol.
 unfold lo_assert_backend_wbu_checker_checker_assert_49_38.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_38_enable lo_assert_38_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (10012%num)
    port_type_10012).
 - change (Some (Store.acc (10012%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H0.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_quiet.

Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_quiet : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 CSRPortHistory.CSRPortHistory.protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [state [Root [_ [H0 [H1 [H2 H3]]]]]] :=
    CSRPortHistory.CSRPortHistory.run choices inputs result Run Protocol.
 unfold lo_assert_backend_wbu_checker_checker_assert_67_20.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_20_enable lo_assert_20_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9976%num)
    port_type_9976).
 - change (Some (Store.acc (9976%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H1.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_quiet.

Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_quiet : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 CSRPortHistory.CSRPortHistory.protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [state [Root [_ [H0 [H1 [H2 H3]]]]]] :=
    CSRPortHistory.CSRPortHistory.run choices inputs result Run Protocol.
 unfold lo_assert_backend_wbu_checker_checker_assert_69_18.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_18_enable lo_assert_18_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9972%num)
    port_type_9972).
 - change (Some (Store.acc (9972%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H2.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_quiet.

Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_quiet : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 CSRPortHistory.CSRPortHistory.protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run _ Protocol.
 have [state [Root [_ [H0 [H1 [H2 H3]]]]]] :=
    CSRPortHistory.CSRPortHistory.run choices inputs result Run Protocol.
 unfold lo_assert_backend_wbu_checker_checker_assert_70_17.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_17_enable lo_assert_17_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
 rewrite Root. move=> _. unfold LoFormalVerification.LoFormalVerification.expr_true. split.
 - exact (CSRIdPredicates.CSRIdPredicates.bit_type (9970%num)
    port_type_9970).
 - change (Some (Store.acc (9970%num) (LoCircuit.LoCircuit.current_values state)) = Some [::true]).
   by rewrite H3.
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_quiet.

