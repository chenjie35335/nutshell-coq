From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone ActualFlatEdgeView LoSelectedPath
 LoSelectedPathFacts ReferenceADDOutputPath ReferenceOutputPathView ReferenceOutputConditions ReferenceOutputViewContract ReferenceAddPathEdgeTypes ReferenceOutputTypedContract ReferenceDecodeFlowView ReferenceADDInstructionView.
Module RV := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem reference_add_input_selected_output choices phase previous sample states
 (view : RV.edge_view choices phase previous sample states) :
 let te := @RV.view_types choices phase previous sample states view in
 let store := RV.C.current_values (@RV.view_state choices phase previous sample states view) in
 Store.acc (9773%num) store = from_nat 32 3211443 ->
 Store.acc (9772%num) store = [::true] ->
 Store.acc (41233%num) store = [::true] ->
 TE.vtyp (15936%num) te = Fuint 5 ->
 Store.acc (15936%num) store = from_nat 5 1 ->
 Store.acc (9113%num) store = DAC.fit (Fuint 64) (Store.acc (33903%num) store).
Proof.
 cbn zeta. move=> Instruction Valid Accept RDType RDValue.
 have Internal := reference_add_instruction_in_view choices phase previous sample states view Instruction Valid Accept.
 apply (reference_output_view_selected_typed choices phase previous sample states view).
 - exact (reference_output_guards_in_view choices phase previous sample states view Internal Valid).
 - exact RDType.
 - exact RDValue.
Qed.
Print Assumptions reference_add_input_selected_output.
