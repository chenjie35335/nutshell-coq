From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit LoFormalVerification.
From NutFixed Require Import FixedNutCoreModel.
From NutProof Require Import LoRootInstances.
From NutFixed Require Import UpdatedStatic CheckerRows CSRPortResetFacts CSRPortResetRun CSRPortResetLift.
Import CheckerRows.CheckerRows CSRPortResetFacts.CSRPortResetFacts CSRPortResetRun.CSRPortResetRun CSRPortResetLift.CSRPortResetLift.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
From NutFixed Require Import CSRPortRelaxed CSRPortIntent.
Module RequestsRelaxed.
Import CSRPortIntent.CSRPortIntent CSRPortRelaxed.
Definition issue q s :=
 corresponds q (76597%num) mscratch_issue (mscratch_reference s) /\
 corresponds q (76567%num) sscratch_issue (sscratch_reference s) /\
 corresponds q (76563%num) pmpcfg0_issue (pmpcfg0_reference s) /\
 corresponds q (76561%num) pmpcfg1_issue (pmpcfg1_reference s).
Definition request_protocol choices inputs :=
 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs -> requests issue choices inputs.
Lemma restore_gate older prev current :
 gate older prev current -> monitored issue older prev current -> source_gates older prev current.
Proof.
 unfold gate,monitored,source_gates.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [state|] //.
 move=> Ready Payload. split; last exact Payload.
 exact (plain _ _ _ Ready).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_49_38_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_49_38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_49_38.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 38 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_38_enable lo_assert_38_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mscratch (10013%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_49_38_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_49_38_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_67_20_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_67_20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_67_20.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 20 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_20_enable lo_assert_20_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_sscratch (9977%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_67_20_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_67_20_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_69_18_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_69_18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_69_18.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 18 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_18_enable lo_assert_18_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_pmpcfg0 (9973%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_69_18_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_69_18_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_70_17_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_70_17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_70_17.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 17 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_17_enable lo_assert_17_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_pmpcfg1 (9971%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_70_17_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_70_17_requests.
End RequestsRelaxed.
From NutFixed Require Import CSRPortAddr.
Module RequestsAddr.
Import CSRPortAddrIntent CSRPortAddrRelaxed.
Definition issue q s :=
 corresponds q (76549%num) pmpaddr3_issue (pmpaddr3_reference s) /\
 corresponds q (76551%num) pmpaddr2_issue (pmpaddr2_reference s) /\
 corresponds q (76553%num) pmpaddr1_issue (pmpaddr1_reference s) /\
 corresponds q (76555%num) pmpaddr0_issue (pmpaddr0_reference s).
Definition request_protocol choices inputs :=
 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs -> requests issue choices inputs.
Lemma restore_gate older prev current :
 gate older prev current -> monitored issue older prev current -> source_gates older prev current.
Proof.
 unfold gate,monitored,source_gates.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [state|] //.
 move=> Ready Payload. split; last exact Payload.
 exact (plain _ _ _ Ready).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_76_11_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_76_11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_76_11.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 11 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_11_enable lo_assert_11_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_pmpaddr3 (9958%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_76_11_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_76_11_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_75_12_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_75_12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_75_12.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 12 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_12_enable lo_assert_12_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_pmpaddr2 (9961%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_75_12_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_75_12_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_74_13_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_74_13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_74_13.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 13 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_13_enable lo_assert_13_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_pmpaddr1 (9963%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_74_13_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_74_13_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_73_14_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_73_14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_73_14.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 14 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_14_enable lo_assert_14_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_pmpaddr0 (9965%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_73_14_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_73_14_requests.
End RequestsAddr.
From NutFixed Require Import CSRPortConfig.
Module RequestsConfig.
Import CSRPortConfigIntent CSRPortConfigRelaxed.
Definition issue q s :=
 corresponds q (76557%num) pmpcfg3_issue (pmpcfg3_reference s) /\
 corresponds q (76559%num) pmpcfg2_issue (pmpcfg2_reference s) /\
 corresponds q (76573%num) stvec_issue (stvec_reference s) /\
 corresponds q (76577%num) scounteren_issue (scounteren_reference s).
Definition request_protocol choices inputs :=
 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs -> requests issue choices inputs.
Lemma restore_gate older prev current :
 gate older prev current -> monitored issue older prev current -> source_gates older prev current.
Proof.
 unfold gate,monitored,source_gates.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [state|] //.
 move=> Ready Payload. split; last exact Payload.
 exact (plain _ _ _ Ready).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_72_15_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_72_15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_72_15.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 15 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_15_enable lo_assert_15_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_pmpcfg3 (9967%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_72_15_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_72_15_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_71_16_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_71_16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_71_16.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 16 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_16_enable lo_assert_16_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_pmpcfg2 (9969%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_71_16_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_71_16_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_61_26_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_61_26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_61_26.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 26 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_26_enable lo_assert_26_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_stvec (9989%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_61_26_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_61_26_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_59_28_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_59_28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_59_28.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 28 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_28_enable lo_assert_28_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_scounteren (9993%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_59_28_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_59_28_requests.
End RequestsConfig.
