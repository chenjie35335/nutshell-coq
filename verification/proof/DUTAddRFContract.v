From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone ActualFlatEdgeView LoSelectedPath LoSelectedPathFacts
 DUTAddRFPaths DUTAddRFConditions DUTAddRFView DUTAddRFTypesView DUTISUOperandFrontier.
Module OC := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem dut_add_rf_reads_from_indices choices phase previous sample states
 (view:OC.edge_view choices phase previous sample states) :
 let te := OC.view_types view in
 let store := OC.C.current_values (OC.view_state view) in
 Store.acc (8099%num) store = from_nat 5 2 ->
 Store.acc (8098%num) store = from_nat 5 3 ->
 Store.acc (46145%num) store = DAC.fit (Fuint 64) (Store.acc (45960%num) store) /\
 Store.acc (46094%num) store = DAC.fit (Fuint 64) (Store.acc (45957%num) store).
Proof.
 cbn zeta. move=> LeftIndex RightIndex.
 have Frontier := isu_operand_frontier_types_in_view choices phase previous sample states view.
 have LeftType : TE.vtyp (8099%num) (OC.view_types view) = Fuint 5.
 { apply (proj1 (List.Forall_forall _ _) Frontier (8099%num,Fuint 5)). cbn[isu_operand_frontier_type_frontier List.In];tauto. }
 have RightType : TE.vtyp (8098%num) (OC.view_types view) = Fuint 5.
 { apply (proj1 (List.Forall_forall _ _) Frontier (8098%num,Fuint 5)). cbn[isu_operand_frontier_type_frontier List.In];tauto. }
 have Types := dut_rf_types_in_view choices phase previous sample states view.
 unfold dut_rf_edges in Types.
 have [LeftTypes RightTypes] := proj1 (List.Forall_app (selected_edge_types (OC.view_types view)) dut_add_rf2_edges dut_add_rf3_edges) Types.
 split.
 - apply (dut_add_rf2_path_value choices phase [::] (OC.view_types view)).
   apply selected_path_ready_from_facts.
   + exact LeftTypes.
   + exact (dut_rf2_view_equations choices phase previous sample states view).
   + exact (dut_add_rf2_conditions choices phase [::] _ _ LeftType LeftIndex).
 - apply (dut_add_rf3_path_value choices phase [::] (OC.view_types view)).
   apply selected_path_ready_from_facts.
   + exact RightTypes.
   + exact (dut_rf3_view_equations choices phase previous sample states view).
   + exact (dut_add_rf3_conditions choices phase [::] _ _ RightType RightIndex).
Qed.
Print Assumptions dut_add_rf_reads_from_indices.
