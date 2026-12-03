From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone DUTOperandSelectors DUTOperandForwardView DUTOperandZeroGateView DUTISUOperandOutput DUTAddRFContract ActualFlatEdgeView.
Module IA := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem isu_add_left_operand choices phase previous inputs states
 (view:IA.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (IA.C.current_values (IA.view_state view)) = word) ->
 Store.acc (8326%num) (IA.C.current_values (IA.view_state view)) =
 low 64 (if ex1 then Store.acc (8017%num) (IA.C.current_values (IA.view_state view))
 else if wb1 then Store.acc (8025%num) (IA.C.current_values (IA.view_state view))
 else Store.acc (45960%num) (IA.C.current_values (IA.view_state view))).
Proof.
 move=> Values.
 have LeftIndex : Store.acc (8099%num) (IA.C.current_values (IA.view_state view)) = from_nat 5 2.
 { apply (Values (8099%num) (Fuint 5) (from_nat 5 2)). cbn[dut_operand_selector_frontier List.In];tauto. }
 have RightIndex : Store.acc (8098%num) (IA.C.current_values (IA.view_state view)) = from_nat 5 3.
 { apply (Values (8098%num) (Fuint 5) (from_nat 5 3)). cbn[dut_operand_selector_frontier List.In];tauto. }
 have [ReadLeft ReadRight] := dut_add_rf_reads_from_indices choices phase previous inputs states view LeftIndex RightIndex.
 rewrite (isu_output_8326_in_view choices phase previous inputs states view).
 rewrite (left_forward_value_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values).
 rewrite (zero_gate_46140_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values).
 rewrite ReadLeft !dut_fit_uint_low.
 destruct ex1,wb1; cbn; rewrite ?(@low_low _ 64 64 (leqnn 64)); reflexivity.
Qed.
Print Assumptions isu_add_left_operand.
Theorem isu_add_right_operand choices phase previous inputs states
 (view:IA.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (IA.C.current_values (IA.view_state view)) = word) ->
 Store.acc (8325%num) (IA.C.current_values (IA.view_state view)) =
 low 64 (if ex2 then Store.acc (8017%num) (IA.C.current_values (IA.view_state view))
 else if wb2 then Store.acc (8025%num) (IA.C.current_values (IA.view_state view))
 else Store.acc (45957%num) (IA.C.current_values (IA.view_state view))).
Proof.
 move=> Values.
 have LeftIndex : Store.acc (8099%num) (IA.C.current_values (IA.view_state view)) = from_nat 5 2.
 { apply (Values (8099%num) (Fuint 5) (from_nat 5 2)). cbn[dut_operand_selector_frontier List.In];tauto. }
 have RightIndex : Store.acc (8098%num) (IA.C.current_values (IA.view_state view)) = from_nat 5 3.
 { apply (Values (8098%num) (Fuint 5) (from_nat 5 3)). cbn[dut_operand_selector_frontier List.In];tauto. }
 have [ReadLeft ReadRight] := dut_add_rf_reads_from_indices choices phase previous inputs states view LeftIndex RightIndex.
 rewrite (isu_output_8325_in_view choices phase previous inputs states view).
 rewrite (right_forward_value_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values).
 rewrite (zero_gate_46090_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values).
 rewrite ReadRight !dut_fit_uint_low.
 destruct ex2,wb2; cbn; rewrite ?(@low_low _ 64 64 (leqnn 64)); reflexivity.
Qed.
Print Assumptions isu_add_right_operand.
