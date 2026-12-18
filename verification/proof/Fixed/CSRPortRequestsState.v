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
From NutFixed Require Import CSRPortIRQ CSRPortIRQIntent CSRPortIRQPolicy CSRPortIRQCones.
Module RequestsIRQ.
Import CSRPortIRQInstructions CSRPortIRQPolicy CSRPortIRQHistory CSRPortIRQRelaxed.
Definition issue q s :=
 corresponds q (76565%num) satp_issue (satp_reference s) /\
 corresponds q (76609%num) misa_issue (misa_reference s) /\
 corresponds q (76585%num) sie_issue (sie_reference s) /\
 corresponds q (76587%num) sip_issue (sip_reference s).
Definition request_protocol choices inputs :=
 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs -> requests issue choices inputs.
Lemma restore_gate older prev current :
 gate older prev current -> monitored issue older prev current -> source_gates older prev current.
Proof.
 unfold gate,monitored,source_gates.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [state|] //.
 move=> Ready Payload. split; last exact Payload.
 destruct Ready as [Control Warm]. split; first exact Control.
 move=> [choices [phase [st [Eq Selected]]]]. apply Warm. rewrite -Eq.
 destruct Selected as [En|Selected]; first exact (selected_commit CSR_satp (9975%num) choices phase st Logic.eq_refl En).
 destruct Selected as [En|Selected]; first exact (selected_commit CSR_misa (10025%num) choices phase st Logic.eq_refl En).
 destruct Selected as [En|Selected]; first exact (selected_commit CSR_sie (9981%num) choices phase st Logic.eq_refl En).
 destruct Selected as [En|Selected]; first exact (selected_commit CSR_sip (9979%num) choices phase st Logic.eq_refl En).
 destruct Selected as [En|Selected]; first exact (selected_commit CSR_mie (10005%num) choices phase st Logic.eq_refl En).
 exact (selected_commit CSR_mip (10007%num) choices phase st Logic.eq_refl Selected).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_68_19_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_68_19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_68_19.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 19 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_19_enable lo_assert_19_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_satp (9975%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_68_19_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_68_19_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_43_44_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_43_44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_43_44.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 44 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_44_enable lo_assert_44_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_misa (10025%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_43_44_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_43_44_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_65_22_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_65_22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_65_22.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 22 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_22_enable lo_assert_22_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_sie (9981%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_65_22_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_65_22_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_66_21_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_66_21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_66_21.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 21 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_21_enable lo_assert_21_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_sip (9979%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_66_21_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_66_21_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_53_34_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_53_34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_53_34.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 34 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_34_enable lo_assert_34_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mie (10005%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_53_34_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_53_34_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_52_35_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_52_35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_52_35.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 35 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_35_enable lo_assert_35_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mip (10007%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_52_35_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_52_35_requests.
End RequestsIRQ.
From NutFixed Require Import CSRPortValue CSRPortValueIntent CSRPortValuePolicy CSRPortValueCones.
Module RequestsValue.
Import CSRPortValueInstructions CSRPortValuePolicy CSRPortValueHistory CSRPortValueRelaxed.
Definition issue q s :=
 corresponds q (76569%num) stval_issue (stval_reference s) /\
 corresponds q (76579%num) mtval_issue (mtval_reference s).
Definition request_protocol choices inputs :=
 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs -> requests issue choices inputs.
Lemma restore_gate older prev current :
 gate older prev current -> monitored issue older prev current -> source_gates older prev current.
Proof.
 unfold gate,monitored,source_gates.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [state|] //.
 move=> Ready Payload. split; last exact Payload.
 destruct Ready as [Control Warm]. split; first exact Control.
 move=> [choices [phase [st [Eq Selected]]]]. apply Warm. rewrite -Eq.
 destruct Selected as [En|Selected]; first exact (selected_commit CSR_stval (9985%num) choices phase st Logic.eq_refl En).
 exact (selected_commit CSR_mtval (9999%num) choices phase st Logic.eq_refl Selected).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_63_24_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_63_24 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_63_24.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 24 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_24_enable lo_assert_24_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_stval (9985%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_63_24_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_63_24_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_56_31_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_56_31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_56_31.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 31 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_31_enable lo_assert_31_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mtval (9999%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_56_31_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_56_31_requests.
End RequestsValue.
From NutFixed Require Import CSRPortStatus CSRPortStatusIntent CSRPortStatusPolicy CSRPortStatusCones.
Module RequestsStatus.
Import CSRPortStatusInstructions CSRPortStatusPolicy CSRPortStatusHistory CSRPortStatusRelaxed.
Definition issue q s :=
 paired q (76599%num) status_issue (status_reference s).
Definition request_protocol choices inputs :=
 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs -> requests issue choices inputs.
Lemma restore_gate older prev current :
 gate older prev current -> monitored issue older prev current -> source_gates older prev current.
Proof.
 unfold gate,monitored,source_gates.
 case: (LoCircuit.LoCircuit.state_at [::] current) => [state|] //.
 move=> Ready Payload. split; last exact Payload.
 destruct Ready as [Control Warm]. split; first exact Control.
 move=> [choices [phase [st [Eq Selected]]]]. apply Warm. rewrite -Eq.
 destruct Selected as [En|Selected]; first exact (selected_commit CSR_sstatus (9983%num) choices phase st Logic.eq_refl En).
 exact (selected_commit CSR_mstatus (10015%num) choices phase st Logic.eq_refl Selected).
Qed.
Theorem lo_assert_backend_wbu_checker_checker_assert_64_23_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_64_23 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_64_23.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 23 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_23_enable lo_assert_23_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_sstatus (9983%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_64_23_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_64_23_requests.
Theorem lo_assert_backend_wbu_checker_checker_assert_48_39_requests : forall choices inputs result,
 generated_lo_run choices inputs = Some result -> lo_assumptions_along choices inputs ->
 request_protocol choices inputs ->
 lo_assert_backend_wbu_checker_checker_assert_48_39 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
 (LoCircuit.LoCircuit.final_state result).
Proof.
 move=> choices inputs result Run Assumptions Source.
 case Count:(LoFormalCircuit.LoFormalCircuit.input_count inputs) => [|n].
 - have [state [Root Disabled]] := empty_disabled choices inputs result Run Count.
 unfold lo_assert_backend_wbu_checker_checker_assert_48_39.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
   lo_module_0_ports lo_module_0_stmts 39 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
   lo_assert_39_enable lo_assert_39_predicate (LoCircuit.LoCircuit.final_state result)
   nutcore_top_lookup nutcore_instance_free)).
   rewrite Root. move=> En.
   have Commit := (selected_commit CSR_mstatus (10015%num) choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs) state Logic.eq_refl En).
   exact (False_rect _ (Bool.diff_true_false (Logic.eq_trans (Logic.eq_sym Disabled) Commit))).
 - have Positive : 0 < LoFormalCircuit.LoFormalCircuit.input_count inputs by rewrite Count.
   exact (lo_assert_backend_wbu_checker_checker_assert_48_39_operands choices inputs result Run Assumptions
    (restore issue source_gates restore_gate choices inputs result Run Positive (Source Positive))).
Qed.
Print Assumptions lo_assert_backend_wbu_checker_checker_assert_48_39_requests.
End RequestsStatus.
