From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone DUTAdd64OutputContract
 DUTAdd64OutputWidth WBUALURFWrite WBUALUWireFacts ALUWritebackPipelineContracts RFBindings.
Module AP := ALUWritebackPipelineContracts.ALUWritebackPipelineContracts.
Theorem add_two_cycles_write_x1 choices first_phase phase older first_inputs previous inputs states :
 OX_R.eval_module choices first_phase 1 [::lo_module_0] (0%num) [::] older first_inputs false = Some previous ->
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous inputs false = Some states ->
 exists before after, OX_C.state_at [::] previous = Some before /\ OX_C.state_at [::] states = Some after /\
 (Store.acc (41617%num) (OX_C.current_values before) = from_nat 7 64 ->
 is_zero (Store.acc (8256%num) (OX_C.current_values before)) = false ->
 Store.acc (7879%num) (OX_C.current_values after) = from_nat 3 0 ->
 is_zero (Store.acc (8144%num) (OX_C.current_values after)) = true ->
 is_zero (Store.acc (8029%num) (OX_C.current_values after)) = false ->
 Store.acc (8027%num) (OX_C.current_values after) = from_nat 5 1 ->
 to_Zpos (Store.acc RFBindings.RFBindings.rf1_id (OX_C.next_registers after)) =
 ((to_Zpos (Store.acc (41619%num) (OX_C.current_values before)) +
 to_Zpos (Store.acc (41618%num) (OX_C.current_values before))) mod 2 ^ 64)%Z).
Proof.
 move=> FirstRun SecondRun.
 have [before [after [BeforeRoot [AfterRoot Carry]]]] :=
 AP.pipe_two_real_cycles choices first_phase phase older first_inputs previous inputs states FirstRun SecondRun.
 have [alu [AluRoot Sum]] := add64_output_successful_evaluation choices first_phase older first_inputs false previous FirstRun.
 rewrite BeforeRoot in AluRoot. have SameAlu := Some_inj AluRoot. subst alu.
 have [sized [SizedRoot Width]] := actual_alu_output_width choices first_phase older first_inputs false previous FirstRun.
 rewrite BeforeRoot in SizedRoot. have SameSized := Some_inj SizedRoot. subst sized.
 have [written [WrittenRoot Write]] := wbu_alu_writes_rf1 choices phase previous inputs states SecondRun.
 rewrite AfterRoot in WrittenRoot. have SameWritten := Some_inj WrittenRoot. subst written.
 exists before,after. split; first exact BeforeRoot. split; first exact AfterRoot.
 move=> AddEnabled Advance Selected Reset Enabled Dest.
 rewrite (Write Selected Reset Enabled Dest) (Carry Advance) wbu_fit64_idempotent.
 rewrite (dut_fit_at_width _ _ Width). exact (Sum AddEnabled).
Qed.
Print Assumptions add_two_cycles_write_x1.
