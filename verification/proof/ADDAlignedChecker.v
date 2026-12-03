From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView
 ADDControlledChecker ReferenceADDArchitecturalContract CheckerX1EqualityView.
Module AV := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem add_aligned_three_cycles_predicate choices first_phase phase older first_inputs previous inputs states check_phase check_inputs checked
 (view:AV.edge_view choices check_phase states check_inputs checked) :
 OX_R.eval_module choices first_phase 1 [::lo_module_0] (0%num) [::] older first_inputs false = Some previous ->
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 OX_R.eval_module choices check_phase 1 [::lo_module_0] (0%num) [::] states check_inputs false = Some checked ->
 exists before after, OX_C.state_at [::] previous = Some before /\ OX_C.state_at [::] states = Some after /\
 let observed := AV.C.current_values (AV.view_state view) in
 (Store.acc (41617%num) (OX_C.current_values before) = from_nat 7 64 ->
 is_zero (Store.acc (8256%num) (OX_C.current_values before)) = false ->
 is_zero (Store.acc (1297%num) (OX_C.current_values before)) = true ->
 is_zero (Store.acc (8320%num) (OX_C.current_values before)) = true ->
 Store.acc (7967%num) (OX_C.current_values before) = from_nat 3 0 ->
 Store.acc (7962%num) (OX_C.current_values before) = from_nat 5 1 ->
 Store.acc (41698%num) (OX_C.current_values before) = [::true] ->
 is_zero (Store.acc (8144%num) (OX_C.current_values after)) = true ->
 Store.acc (9773%num) observed = from_nat 32 3211443 ->
 Store.acc (9772%num) observed = [::true] ->
 Store.acc (9626%num) observed = [::true;true] ->
 to_Zpos (Store.acc (41619%num) (OX_C.current_values before)) = to_Zpos (Store.acc (9759%num) observed) ->
 to_Zpos (Store.acc (41618%num) (OX_C.current_values before)) = to_Zpos (Store.acc (9757%num) observed) ->
 Store.acc (8768%num) observed = [::true]).
Proof.
 move=> FirstRun SecondRun CheckRun.
 have [before [after [observed [BeforeRoot [AfterRoot [ObservedRoot DUT]]]]]] :=
 add_three_cycles_checker_captured_controls choices first_phase phase older first_inputs previous inputs states check_phase check_inputs checked FirstRun SecondRun CheckRun.
 rewrite (AV.view_root view) in ObservedRoot.
 have Equal := Some_inj ObservedRoot. subst observed.
 exists before,after. split; first exact BeforeRoot. split; first exact AfterRoot.
 cbn zeta. move=> Add Advance ResetBefore NoFlush FU Dest Wen ResetAfter Instruction Valid Privilege Left Right.
 have DUTSum := DUT Add Advance ResetBefore NoFlush FU Dest Wen ResetAfter.
 have RefSum := reference_add_mmode_current_rf choices check_phase states check_inputs checked view CheckRun Instruction Valid Privilege.
 apply (checker_x1_equal_in_view choices check_phase states check_inputs checked view).
 by rewrite DUTSum RefSum Left Right.
Qed.
Print Assumptions add_aligned_three_cycles_predicate.
