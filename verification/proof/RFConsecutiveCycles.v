From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalCircuit.
From NutProof Require Import NutCoreModel RFBindings RFWidthContracts RFHoldCycles.
Module RFConsecutiveCycles.
Module C := LoCircuit.LoCircuit.
Module R := LoFormalCircuit.LoFormalCircuit.
Import RFBindings.RFBindings.
Theorem rf1_two_real_cycles_hold choices previous_phase phase older previous_inputs previous inputs states :
 R.eval_module choices previous_phase 1 [::lo_module_0] (0%num) [::] older previous_inputs false = Some previous ->
 R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists state, C.state_at [::] states = Some state /\
 (is_zero (Store.acc (8144%num) (C.current_values state)) = true ->
  is_zero (Store.acc (8029%num) (C.current_values state)) = true ->
  Store.acc rf1_id (C.next_registers state) = Store.acc rf1_id (C.current_values state)).
Proof.
 move=> PreviousRun Run.
 have [old_state [Previous Width]] := RFWidthContracts.RFWidthContracts.rf1_actual_next_width
 choices previous_phase older previous_inputs previous PreviousRun.
 exact (RFHoldCycles.RFHoldCycles.rf1_disabled_cycle_holds choices phase previous inputs states old_state Previous Width Run).
Qed.
Print Assumptions rf1_two_real_cycles_hold.
End RFConsecutiveCycles.
