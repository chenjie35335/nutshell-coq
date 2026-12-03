From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64OutputContract
 DUTAdd64OutputWidth WBUALURFWrite WBUALUWireFacts ALUWritebackPipelineContracts RFBindings.
From NutProof Require Import ADDTwoCycleWriteback RFStateContracts.
From NutProof Require Import ADDThreeCycleObservation CheckerX1Contract.
Theorem add_three_cycles_checker_x1 choices first_phase phase older first_inputs previous inputs states check_phase check_inputs checked :
 OX_R.eval_module choices first_phase 1 [::lo_module_0] (0%num) [::] older first_inputs false = Some previous ->
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 OX_R.eval_module choices check_phase 1 [::lo_module_0] (0%num) [::] states check_inputs false = Some checked ->
 exists before after observed, OX_C.state_at [::] previous = Some before /\ OX_C.state_at [::] states = Some after /\
 OX_C.state_at [::] checked = Some observed /\
 (Store.acc (41617%num) (OX_C.current_values before) = from_nat 7 64 ->
 is_zero (Store.acc (8256%num) (OX_C.current_values before)) = false ->
 Store.acc (7879%num) (OX_C.current_values after) = from_nat 3 0 ->
 is_zero (Store.acc (8144%num) (OX_C.current_values after)) = true ->
 is_zero (Store.acc (8029%num) (OX_C.current_values after)) = false ->
 Store.acc (8027%num) (OX_C.current_values after) = from_nat 5 1 ->
 to_Zpos (Store.acc (8598%num) (OX_C.current_values observed)) =
 ((to_Zpos (Store.acc (41619%num) (OX_C.current_values before)) +
 to_Zpos (Store.acc (41618%num) (OX_C.current_values before))) mod 2 ^ 64)%Z).
Proof.
 move=> FirstRun SecondRun CheckRun.
 have [before [after [observed [BeforeRoot [AfterRoot [ObservedRoot Result]]]]]] :=
 add_three_cycles_observe_x1 choices first_phase phase older first_inputs previous inputs states check_phase check_inputs checked FirstRun SecondRun CheckRun.
 have [wired [WiredRoot Wire]] := checker_x1_successful_evaluation choices check_phase states check_inputs false checked CheckRun.
 rewrite ObservedRoot in WiredRoot. have Equal := Some_inj WiredRoot. subst wired.
 exists before,after,observed. split; first exact BeforeRoot. split; first exact AfterRoot. split; first exact ObservedRoot.
 move=> AddEnabled Advance Selected Reset Enabled Dest.
 have Value := Result AddEnabled Advance Selected Reset Enabled Dest.
 cbn [RFBindings.RFBindings.rf1_id] in Value.
 rewrite Wire dut_fit_uint_low -to_Zpos_mod_pow2 Value.
 rewrite Z.mod_mod; [reflexivity|discriminate].
Qed.
Print Assumptions add_three_cycles_checker_x1.
