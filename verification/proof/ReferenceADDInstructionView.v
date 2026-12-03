From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import NutCoreModel DUTAdd64Cone ActualFlatEdgeView ReferenceDecodeNodes
 ReferenceDecodeView ReferenceDecodeViewTypes ReferenceADDInstructionSelection.
Module IV := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem reference_add_instruction_in_view choices phase previous sample states
 (view:IV.edge_view choices phase previous sample states) :
 let store := IV.C.current_values (IV.view_state view) in
 Store.acc (9773%num) store = from_nat 32 3211443 ->
 Store.acc (9772%num) store = [::true] ->
 Store.acc (41233%num) store = [::true] ->
 Store.acc (14936%num) store = from_nat 32 3211443.
Proof.
 cbn zeta. move=> Input Valid Accept.
 have Nodes := reference_decode_view_equations choices phase previous sample states view.
 have Node statement : List.In statement reference_decode_statements ->
 dut_add64_node_equation choices phase [::] (IV.view_types view)
 (IV.C.current_values (IV.view_state view)) statement.
 { exact (proj1 (List.Forall_forall _ _) Nodes statement). }
 apply (reference_add_instruction_selection choices phase [::] (IV.view_types view)
 (IV.C.current_values (IV.view_state view))).
 - apply (reference_decode_view_wire_types choices phase previous sample states view).
   by left.
 - exact Input.
 - exact Valid.
 - exact Accept.
 - apply Node. unfold reference_decode_statements; by left.
 - apply Node. unfold reference_decode_statements; by right; left.
 - apply Node. unfold reference_decode_statements; by right; right; left.
Qed.
Print Assumptions reference_add_instruction_in_view.
