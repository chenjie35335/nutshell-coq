From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone ActualFlatEdgeView LoSelectedPath
 LoSelectedPathFacts ReferenceADDOutputPath ReferenceOutputPathView ReferenceOutputConditions.
Module RV := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem reference_output_view_selected choices phase previous sample states
 (view : RV.edge_view choices phase previous sample states) :
 let te := @RV.view_types choices phase previous sample states view in
 let store := RV.C.current_values (@RV.view_state choices phase previous sample states view) in
 List.Forall (selected_edge_types te) reference_add_output_edges ->
 (forall identifier expected, List.In (identifier,expected) reference_output_guard_values ->
 Store.acc identifier store = [::expected]) ->
 TE.vtyp (15936%num) te = Fuint 5 ->
 Store.acc (15936%num) store = from_nat 5 1 ->
 Store.acc (9113%num) store = DAC.fit (Fuint 64) (Store.acc (33903%num) store).
Proof.
 cbn zeta. move=> Types Guards RDType RDValue.
 apply (reference_add_output_path_value choices phase [::]
   (@RV.view_types choices phase previous sample states view)).
 apply selected_path_ready_from_facts.
 - exact Types.
 - exact (reference_output_path_view_equations choices phase previous sample states view).
 - exact (reference_output_conditions_from_values choices phase [::] _ _ Guards RDType RDValue).
Qed.
Print Assumptions reference_output_view_selected.
