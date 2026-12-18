From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutFixed Require Import FixedNutCoreModel CheckerRows CheckerGuardedConditions
 MemoryDataQueueWidth MemoryDataQueueAddress PCBoundary EventPortSources EventPortOrigin.
Module GuardedEndpointConditions.
Import CheckerRows.CheckerRows.
Module G := CheckerGuardedConditions.CheckerGuardedConditions.
Module E := EventPortSources.EventPortSources.
Module R := LoFormalCircuit.LoFormalCircuit.
Module C := LoCircuit.LoCircuit.
(* These wrappers remove protocol requirements on disabled observations.
   They do not prove the remaining active ISA/pipeline correspondence. *)
Definition condition82 choices inputs result :=
 G.applies store_width choices inputs result (MemoryDataQueueWidth.store_width_scope choices inputs).
Theorem assertion82 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition82 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_5_82 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift store_width choices inputs result (MemoryDataQueueWidth.store_width_scope choices inputs) Run); last exact Need.
 exact (MemoryDataQueueWidth.store_width_either_path choices inputs result Run).
Qed.
Print Assumptions assertion82.
Definition condition85 choices inputs result :=
 G.applies load_width choices inputs result (MemoryDataQueueWidth.load_width_scope choices inputs).
Theorem assertion85 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition85 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_2_85 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift load_width choices inputs result (MemoryDataQueueWidth.load_width_scope choices inputs) Run); last exact Need.
 exact (MemoryDataQueueWidth.load_width_either_path choices inputs result Run).
Qed.
Print Assumptions assertion85.
Definition condition83 choices inputs result :=
 G.applies store_addr choices inputs result (MemoryDataQueueAddress.store_address_scope choices inputs).
Theorem assertion83 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition83 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_4_83 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift store_addr choices inputs result (MemoryDataQueueAddress.store_address_scope choices inputs) Run); last exact Need.
 exact (MemoryDataQueueAddress.store_address_either_path choices inputs result Run).
Qed.
Print Assumptions assertion83.
Definition condition86 choices inputs result :=
 G.applies load_addr choices inputs result (MemoryDataQueueAddress.load_address_scope choices inputs).
Theorem assertion86 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition86 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_1_86 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift load_addr choices inputs result (MemoryDataQueueAddress.load_address_scope choices inputs) Run); last exact Need.
 exact (MemoryDataQueueAddress.load_address_either_path choices inputs result Run).
Qed.
Print Assumptions assertion86.
Definition condition77 choices inputs result :=
 G.applies PC_now choices inputs result (PCBoundary.PCBoundary.supported choices inputs result).
Theorem assertion77 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition77 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_10_77 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift PC_now choices inputs result (PCBoundary.PCBoundary.supported choices inputs result) Run); last exact Need.
 exact (PCBoundary.PCBoundary.assertion77 choices inputs result Run).
Qed.
Print Assumptions assertion77.
Definition condition6 choices inputs result :=
 G.applies event_exceptionInst choices inputs result (E.supported choices inputs EventPortCombined.EventPortCombined.opcode (fun s => is_zero (Store.acc 75730%num s) = false)).
Theorem assertion6 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition6 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_81_6 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift event_exceptionInst choices inputs result (E.supported choices inputs EventPortCombined.EventPortCombined.opcode (fun s => is_zero (Store.acc 75730%num s) = false)) Run); last exact Need.
 exact (E.assertion6 choices inputs result Run).
Qed.
Print Assumptions assertion6.
Definition condition7 choices inputs result :=
 G.applies event_exceptionPC choices inputs result (E.supported choices inputs EventPortCombined.EventPortCombined.any_issue EventPortCombined.EventPortCombined.any_issue /\ EventPortOrigin.EventPortOrigin.supported choices inputs).
Theorem assertion7 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition7 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_80_7 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift event_exceptionPC choices inputs result (E.supported choices inputs EventPortCombined.EventPortCombined.any_issue EventPortCombined.EventPortCombined.any_issue /\ EventPortOrigin.EventPortOrigin.supported choices inputs) Run); last exact Need.
 move=> [Scope PC]. exact (E.assertion7 choices inputs result Run Scope PC).
Qed.
Print Assumptions assertion7.
Definition condition8 choices inputs result :=
 G.applies event_cause choices inputs result (E.supported choices inputs EventPortCombined.EventPortCombined.any_issue E.destination).
Theorem assertion8 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition8 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_79_8 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift event_cause choices inputs result (E.supported choices inputs EventPortCombined.EventPortCombined.any_issue E.destination) Run); last exact Need.
 exact (E.assertion8 choices inputs result Run).
Qed.
Print Assumptions assertion8.
Definition condition10 choices inputs result :=
 G.applies event_valid choices inputs result (E.supported choices inputs EventPortCombined.EventPortCombined.any_issue EventPortCombined.EventPortCombined.any_issue).
Theorem assertion10 choices inputs result :
 generated_lo_run choices inputs = Some result ->
 condition10 choices inputs result ->
 lo_assert_backend_wbu_checker_checker_assert_77_10 choices (R.observation_phase inputs) (C.final_state result).
Proof.
 move=> Run Need.
 apply (G.lift event_valid choices inputs result (E.supported choices inputs EventPortCombined.EventPortCombined.any_issue EventPortCombined.EventPortCombined.any_issue) Run); last exact Need.
 exact (E.assertion10 choices inputs result Run).
Qed.
Print Assumptions assertion10.
End GuardedEndpointConditions.
