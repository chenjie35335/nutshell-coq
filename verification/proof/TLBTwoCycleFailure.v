From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualTLBNonReadCycle ActualTLBRegisterCarry ActualTLBFailureCycle.
Module T2C := LoCircuit.LoCircuit.
Module T2R := LoFormalCircuit.LoFormalCircuit.

(* This is an event-conditional theorem about two complete actual evaluator
   calls. It does not assert existence of the event or of a generated trace. *)
Theorem tlb2_two_actual_cycles_fail choices first_phase second_phase previous
 first_sample first_states second_sample second_states first_state second_state :
 T2R.eval_module choices first_phase 1 [::lo_module_0] (0%num) [::]
 previous first_sample false = Some first_states ->
 T2R.eval_module choices second_phase 1 [::lo_module_0] (0%num) [::]
 first_states second_sample false = Some second_states ->
 T2C.state_at [::] first_states = Some first_state ->
 tlb_non_read_response first_state ->
 T2C.state_at [::] second_states = Some second_state ->
 Store.acc (3623%num) (T2C.current_values second_state) = [::false] ->
 ~ lo_assert_dtlb_tlbExec_assert_2 choices second_phase second_states.
Proof.
 move=> First Second FirstRoot Event SecondRoot Reset.
 have [witness [Lookup Next]] := tlb_actual_non_read_response_next_registers choices first_phase
 previous first_sample first_states First.
 rewrite FirstRoot in Lookup. have Equal := Some_inj Lookup. subst witness.
 have [EnableNext ValidNext] := Next Event.
 have [current [CurrentRoot [EnableCarry ValidCarry]]] :=
 tlb_actual_current_registers_from_previous_next choices second_phase first_states first_state
 second_sample second_states FirstRoot Second.
 rewrite SecondRoot in CurrentRoot. have EqualCurrent := Some_inj CurrentRoot. subst current.
 rewrite EnableNext in EnableCarry. rewrite ValidNext in ValidCarry.
 have [checked [CheckedRoot Failure]] := tlb_actual_checker_false_from_current_registers choices second_phase
 first_states second_sample second_states Second.
 rewrite SecondRoot in CheckedRoot. have EqualChecked := Some_inj CheckedRoot. subst checked.
 exact (Failure EnableCarry ValidCarry Reset).
Qed.
Print Assumptions tlb2_two_actual_cycles_fail.
