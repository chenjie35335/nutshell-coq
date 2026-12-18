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
From NutFixed Require Import CSRPortTrap.
Module RequestsTrap.
Import CSRPortTrapIntent CSRPortTrapRelaxed.
Definition issue q s :=
 corresponds q (76571%num) sepc_issue (sepc_reference s) /\
 corresponds q (76575%num) scause_issue (scause_reference s) /\
 corresponds q (76581%num) mcause_issue (mcause_reference s) /\
 corresponds q (76593%num) mcounteren_issue (mcounteren_reference s).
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
Theorem lo_assert_backend_wbu_checker_checker_assert_62_25_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_62_25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_62_25.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 25 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_25_enable lo_assert_25_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_sepc (9987%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_62_25_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_62_25_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_60_27_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_60_27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_60_27.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 27 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_27_enable lo_assert_27_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_scause (9991%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_60_27_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_60_27_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_55_32_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_55_32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_55_32.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 32 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_32_enable lo_assert_32_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mcause (10001%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_55_32_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_55_32_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_51_36_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_51_36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_51_36.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 36 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_36_enable lo_assert_36_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mcounteren (10009%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_51_36_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_51_36_requests.
End RequestsTrap.
From NutFixed Require Import CSRPortGuard CSRPortGuardIntent CSRPortGuardPolicy.
Module RequestsGuard.
Import CSRPortGuardIntent.Instructions CSRPortGuardPolicy.CSRPortGuardPolicy CSRPortGuardRelaxed.
Definition issue q s :=
 corresponds q (76583%num) EPC (Store.acc (20529%num) s) mepc_issue (mepc_reference s) /\
 corresponds q (76595%num) VEC (Store.acc (19340%num) s) mtvec_issue (mtvec_reference s) /\
 corresponds q (76589%num) IRQ (Store.acc (21020%num) s) mideleg_issue (mideleg_reference s) /\
 corresponds q (76591%num) EXC (Store.acc (21023%num) s) medeleg_issue (medeleg_reference s).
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
Theorem lo_assert_backend_wbu_checker_checker_assert_54_33_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_54_33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_54_33.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 33 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_33_enable lo_assert_33_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mepc (10003%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_54_33_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_54_33_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_50_37_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_50_37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_50_37.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 37 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_37_enable lo_assert_37_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mtvec (10011%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_50_37_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_50_37_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_58_29_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_58_29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_58_29.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 29 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_29_enable lo_assert_29_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mideleg (9995%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_58_29_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_58_29_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_57_30_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_57_30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_57_30.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 30 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_30_enable lo_assert_30_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_medeleg (9997%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_57_30_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_57_30_requests.
End RequestsGuard.
