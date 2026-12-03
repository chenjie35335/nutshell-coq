From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone ActualFlatEdgeView LoSelectedPath LoSelectedPathFacts
 ReferenceADDOperandPaths ReferenceADDOperandConditions ReferenceADDOperandView ReferenceADDOperandTypesView.
Module OC := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem reference_add_operands_from_indices choices phase previous sample states
 (view:OC.edge_view choices phase previous sample states) :
 let te := OC.view_types view in
 let store := OC.C.current_values (OC.view_state view) in
 TE.vtyp (21679%num) te = Fuint 5 -> Store.acc (21679%num) store = from_nat 5 2 ->
 TE.vtyp (36247%num) te = Fuint 5 -> Store.acc (36247%num) store = from_nat 5 3 ->
 Store.acc (33906%num) store = DAC.fit (Fuint 64) (Store.acc (9760%num) store) /\
 Store.acc (33905%num) store = DAC.fit (Fuint 64) (Store.acc (9758%num) store).
Proof.
 cbn zeta. move=> LeftType LeftIndex RightType RightIndex.
 have Types := reference_operand_types_in_view choices phase previous sample states view.
 unfold reference_operand_edges in Types.
 have [LeftTypes RightTypes] := proj1 (List.Forall_app (selected_edge_types (OC.view_types view)) reference_add_operand2_edges reference_add_operand3_edges) Types.
 split.
 - apply (reference_add_operand2_path_value choices phase [::] (OC.view_types view)).
   apply selected_path_ready_from_facts.
   + exact LeftTypes.
   + exact (reference_operand2_view_equations choices phase previous sample states view).
   + exact (reference_add_operand2_conditions choices phase [::] _ _ LeftType LeftIndex).
 - apply (reference_add_operand3_path_value choices phase [::] (OC.view_types view)).
   apply selected_path_ready_from_facts.
   + exact RightTypes.
   + exact (reference_operand3_view_equations choices phase previous sample states view).
   + exact (reference_add_operand3_conditions choices phase [::] _ _ RightType RightIndex).
Qed.
Print Assumptions reference_add_operands_from_indices.
