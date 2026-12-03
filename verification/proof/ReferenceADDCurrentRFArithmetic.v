From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel OriginalX0Assertion DUTAdd64Cone ActualFlatEdgeView
 ReferenceADDContract ReferenceADDSelectedOutput ReferenceADDSelectedArithmetic ReferenceADDInstructionView ReferenceAddRDView ReferenceADDInputArithmetic ReferenceADDOperandContract ReferenceADDRFArithmetic ReferenceRFInputRegisters.
Module SA := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem reference_add_current_rf_arithmetic choices phase previous sample states
 (view:SA.edge_view choices phase previous sample states) :
 OX_R.eval_module choices phase 1 [::lo_module_0] (0%num) [::] previous sample false = Some states ->
 let store := SA.C.current_values (SA.view_state view) in
 Store.acc (9773%num) store = from_nat 32 3211443 ->
 Store.acc (9772%num) store = [::true] ->
 Store.acc (41233%num) store = [::true] ->
 TE.vtyp (21679%num) (SA.view_types view) = Fuint 5 ->
 Store.acc (21679%num) store = from_nat 5 2 ->
 TE.vtyp (36247%num) (SA.view_types view) = Fuint 5 ->
 Store.acc (36247%num) store = from_nat 5 3 ->
 to_Zpos (Store.acc (9113%num) store) =
 ((to_Zpos (Store.acc (9759%num) store) + to_Zpos (Store.acc (9757%num) store)) mod 2^64)%Z.
Proof.
 cbn zeta. move=> Run Instruction Valid Accept LeftType LeftIndex RightType RightIndex.
 have Sum := reference_add_rf_input_arithmetic choices phase previous sample states view Run Instruction Valid Accept LeftType LeftIndex RightType RightIndex.
 have Left := reference_rf_input_9760_in_view choices phase previous sample states view.
 have Right := reference_rf_input_9758_in_view choices phase previous sample states view.
 rewrite Left Right !dut_fit_uint_low -!to_Zpos_mod_pow2 in Sum.
 rewrite -Z.add_mod in Sum; [exact Sum|discriminate].
Qed.
Print Assumptions reference_add_current_rf_arithmetic.
