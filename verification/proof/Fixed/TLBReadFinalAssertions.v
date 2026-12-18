From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From firrtl Require Import LoCircuit LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel TLBDIndividualProof TLBIIndividualProof TLBDRunScope TLBIRunScope.

(* Named endpoints for all six unchanged generated assertions. Each policy
   has a proved necessity direction on the same actual generated run. The
   original unconditional admitted theorems remain untouched. *)
Theorem lo_assert_dtlb_tlbExec_assert_2_0_under_read_policy choices inputs result :
 generated_lo_run choices inputs = Some result ->
 TLBDRunScope.TLBDRunScope.supported IndividualDEdge.Data choices inputs ->
 lo_assert_dtlb_tlbExec_assert_2_0 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result).
Proof. exact (TLBDRunScope.TLBDRunScope.sufficient IndividualDEdge.Data choices inputs result). Qed.
Theorem lo_assert_dtlb_tlbExec_assert_2_0_policy_exact choices inputs result :
 generated_lo_run choices inputs = Some result ->
 (lo_assert_dtlb_tlbExec_assert_2_0 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result) <->
  TLBDRunScope.TLBDRunScope.supported IndividualDEdge.Data choices inputs).
Proof. exact (TLBDRunScope.TLBDRunScope.assertion_iff IndividualDEdge.Data choices inputs result). Qed.
Print Assumptions lo_assert_dtlb_tlbExec_assert_2_0_under_read_policy.
Print Assumptions lo_assert_dtlb_tlbExec_assert_2_0_policy_exact.

Theorem lo_assert_dtlb_tlbExec_assert_1_1_under_read_policy choices inputs result :
 generated_lo_run choices inputs = Some result ->
 TLBDRunScope.TLBDRunScope.supported IndividualDEdge.Address choices inputs ->
 lo_assert_dtlb_tlbExec_assert_1_1 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result).
Proof. exact (TLBDRunScope.TLBDRunScope.sufficient IndividualDEdge.Address choices inputs result). Qed.
Theorem lo_assert_dtlb_tlbExec_assert_1_1_policy_exact choices inputs result :
 generated_lo_run choices inputs = Some result ->
 (lo_assert_dtlb_tlbExec_assert_1_1 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result) <->
  TLBDRunScope.TLBDRunScope.supported IndividualDEdge.Address choices inputs).
Proof. exact (TLBDRunScope.TLBDRunScope.assertion_iff IndividualDEdge.Address choices inputs result). Qed.
Print Assumptions lo_assert_dtlb_tlbExec_assert_1_1_under_read_policy.
Print Assumptions lo_assert_dtlb_tlbExec_assert_1_1_policy_exact.

Theorem lo_assert_dtlb_tlbExec_assert_2_under_read_policy choices inputs result :
 generated_lo_run choices inputs = Some result ->
 TLBDRunScope.TLBDRunScope.supported IndividualDEdge.Valid choices inputs ->
 lo_assert_dtlb_tlbExec_assert_2 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result).
Proof. exact (TLBDRunScope.TLBDRunScope.sufficient IndividualDEdge.Valid choices inputs result). Qed.
Theorem lo_assert_dtlb_tlbExec_assert_2_policy_exact choices inputs result :
 generated_lo_run choices inputs = Some result ->
 (lo_assert_dtlb_tlbExec_assert_2 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result) <->
  TLBDRunScope.TLBDRunScope.supported IndividualDEdge.Valid choices inputs).
Proof. exact (TLBDRunScope.TLBDRunScope.assertion_iff IndividualDEdge.Valid choices inputs result). Qed.
Print Assumptions lo_assert_dtlb_tlbExec_assert_2_under_read_policy.
Print Assumptions lo_assert_dtlb_tlbExec_assert_2_policy_exact.

Theorem lo_assert_itlb_tlbExec_assert_2_3_under_read_policy choices inputs result :
 generated_lo_run choices inputs = Some result ->
 TLBIRunScope.TLBIRunScope.supported IndividualIEdge.Data choices inputs ->
 lo_assert_itlb_tlbExec_assert_2_3 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result).
Proof. exact (TLBIRunScope.TLBIRunScope.sufficient IndividualIEdge.Data choices inputs result). Qed.
Theorem lo_assert_itlb_tlbExec_assert_2_3_policy_exact choices inputs result :
 generated_lo_run choices inputs = Some result ->
 (lo_assert_itlb_tlbExec_assert_2_3 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result) <->
  TLBIRunScope.TLBIRunScope.supported IndividualIEdge.Data choices inputs).
Proof. exact (TLBIRunScope.TLBIRunScope.assertion_iff IndividualIEdge.Data choices inputs result). Qed.
Print Assumptions lo_assert_itlb_tlbExec_assert_2_3_under_read_policy.
Print Assumptions lo_assert_itlb_tlbExec_assert_2_3_policy_exact.

Theorem lo_assert_itlb_tlbExec_assert_1_4_under_read_policy choices inputs result :
 generated_lo_run choices inputs = Some result ->
 TLBIRunScope.TLBIRunScope.supported IndividualIEdge.Address choices inputs ->
 lo_assert_itlb_tlbExec_assert_1_4 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result).
Proof. exact (TLBIRunScope.TLBIRunScope.sufficient IndividualIEdge.Address choices inputs result). Qed.
Theorem lo_assert_itlb_tlbExec_assert_1_4_policy_exact choices inputs result :
 generated_lo_run choices inputs = Some result ->
 (lo_assert_itlb_tlbExec_assert_1_4 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result) <->
  TLBIRunScope.TLBIRunScope.supported IndividualIEdge.Address choices inputs).
Proof. exact (TLBIRunScope.TLBIRunScope.assertion_iff IndividualIEdge.Address choices inputs result). Qed.
Print Assumptions lo_assert_itlb_tlbExec_assert_1_4_under_read_policy.
Print Assumptions lo_assert_itlb_tlbExec_assert_1_4_policy_exact.

Theorem lo_assert_itlb_tlbExec_assert_5_under_read_policy choices inputs result :
 generated_lo_run choices inputs = Some result ->
 TLBIRunScope.TLBIRunScope.supported IndividualIEdge.Valid choices inputs ->
 lo_assert_itlb_tlbExec_assert_5 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result).
Proof. exact (TLBIRunScope.TLBIRunScope.sufficient IndividualIEdge.Valid choices inputs result). Qed.
Theorem lo_assert_itlb_tlbExec_assert_5_policy_exact choices inputs result :
 generated_lo_run choices inputs = Some result ->
 (lo_assert_itlb_tlbExec_assert_5 choices (LoFormalCircuit.LoFormalCircuit.observation_phase inputs)
  (LoCircuit.LoCircuit.final_state result) <->
  TLBIRunScope.TLBIRunScope.supported IndividualIEdge.Valid choices inputs).
Proof. exact (TLBIRunScope.TLBIRunScope.assertion_iff IndividualIEdge.Valid choices inputs result). Qed.
Print Assumptions lo_assert_itlb_tlbExec_assert_5_under_read_policy.
Print Assumptions lo_assert_itlb_tlbExec_assert_5_policy_exact.

