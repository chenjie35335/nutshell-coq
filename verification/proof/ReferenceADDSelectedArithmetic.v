From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView
 ReferenceADDContract ReferenceADDSelectedOutput.
Module SA := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem reference_add_selected_arithmetic choices phase previous sample states
 (view:SA.edge_view choices phase previous sample states) :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 let store := SA.C.current_values (SA.view_state view) in
 Store.acc (9773%num) store = from_nat 32 3211443 ->
 Store.acc (9772%num) store = [::true] ->
 Store.acc (41233%num) store = [::true] ->
 TE.vtyp (15936%num) (SA.view_types view) = Fuint 5 ->
 Store.acc (15936%num) store = from_nat 5 1 ->
 to_Zpos (Store.acc (9113%num) store) =
 ((to_Zpos (Store.acc (33906%num) store) + to_Zpos (Store.acc (33905%num) store)) mod 2^64)%Z.
Proof.
 cbn zeta. move=> Run Instruction Valid Accept RDType RDValue.
 have Selected := reference_add_input_selected_output choices phase previous sample states view Instruction Valid Accept RDType RDValue.
 have [state [Root Sum]] := reference_add_successful_evaluation choices phase previous sample false states Run.
 rewrite (SA.view_root view) in Root.
 have Equal := Some_inj Root. subst state.
 rewrite Selected dut_fit_uint_low -to_Zpos_mod_pow2 Sum.
 rewrite Z.mod_mod; [reflexivity|discriminate].
Qed.
Print Assumptions reference_add_selected_arithmetic.
