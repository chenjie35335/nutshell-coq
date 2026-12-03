From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandForwardMux OperandZeroGateNode DUTOperandSelectors DUTOperandSelectorContract DUTOperandMaskedView DUTISUOperandView DUTISUOperandTypes DUTISUOperandFrontier ActualFlatEdgeView.
Module ZV := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem zero_gate_46140_in_view choices phase previous inputs states
 (view:ZV.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (ZV.C.current_values (ZV.view_state view)) = word) ->
 Store.acc (46140%num) (ZV.C.current_values (ZV.view_state view)) = low 64 (Store.acc (46145%num) (ZV.C.current_values (ZV.view_state view))).
Proof.
 move=> Values.
 have Guard := selector_46146_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have E : DAN.final_node_equation choices phase [::] (ZV.view_types view) (ZV.C.current_values (ZV.view_state view)) (46140%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46146%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (46145%num))).
 { apply masked_equation_in_view. cbn[DUTISUOperandNodes.dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (46145%num) (ZV.view_types view) = Fuint 64.
 { apply (dut_isu_operand_types_from_formal_node_equations choices phase [::] (ZV.view_types view) (ZV.C.current_values (ZV.view_state view))).
 - exact (isu_operand_frontier_types_in_view choices phase previous inputs states view).
 - exact (dut_isu_operand_view_equations choices phase previous inputs states view).
 - cbn[dut_isu_operand_type_targets List.In];tauto. }
 exact (proj2 (operand_zero_gate_node choices phase [::] _ _ (46140%num) (46146%num) (46145%num) false E T Guard)).
Qed.
Print Assumptions zero_gate_46140_in_view.
Theorem zero_gate_46090_in_view choices phase previous inputs states
 (view:ZV.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (ZV.C.current_values (ZV.view_state view)) = word) ->
 Store.acc (46090%num) (ZV.C.current_values (ZV.view_state view)) = low 64 (Store.acc (46094%num) (ZV.C.current_values (ZV.view_state view))).
Proof.
 move=> Values.
 have Guard := selector_46095_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have E : DAN.final_node_equation choices phase [::] (ZV.view_types view) (ZV.C.current_values (ZV.view_state view)) (46090%num)
 (@Emux VarOrder.T (@Eref VarOrder.T (46095%num)) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T (46094%num))).
 { apply masked_equation_in_view. cbn[DUTISUOperandNodes.dut_isu_operand_statements List.In];tauto. }
 have T : TE.vtyp (46094%num) (ZV.view_types view) = Fuint 64.
 { apply (dut_isu_operand_types_from_formal_node_equations choices phase [::] (ZV.view_types view) (ZV.C.current_values (ZV.view_state view))).
 - exact (isu_operand_frontier_types_in_view choices phase previous inputs states view).
 - exact (dut_isu_operand_view_equations choices phase previous inputs states view).
 - cbn[dut_isu_operand_type_targets List.In];tauto. }
 exact (proj2 (operand_zero_gate_node choices phase [::] _ _ (46090%num) (46095%num) (46094%num) false E T Guard)).
Qed.
Print Assumptions zero_gate_46090_in_view.
