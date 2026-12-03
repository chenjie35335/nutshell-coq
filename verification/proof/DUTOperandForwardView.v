From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone OperandForwardMux OperandFittedForwardMux DUTOperandSelectors DUTOperandSelectorContract DUTOperandMaskedView DUTOperandOrView ActualFlatEdgeView.
Module FV := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem left_forward_value_in_view choices phase previous inputs states
 (view:FV.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (FV.C.current_values (FV.view_state view)) = word) ->
 Store.acc (46011%num) (FV.C.current_values (FV.view_state view)) =
 low 64 (if ex1 then Store.acc (8017%num) (FV.C.current_values (FV.view_state view))
 else if wb1 then Store.acc (8025%num) (FV.C.current_values (FV.view_state view))
 else Store.acc (46140%num) (FV.C.current_values (FV.view_state view))).
Proof.
 move=> Values.
 have G0 := selector_46144_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have G1 : Store.acc (46007%num) (FV.C.current_values (FV.view_state view)) = [::ex1].
 { apply (Values (46007%num) (Fuint 1) [::ex1]). cbn[dut_operand_selector_frontier List.In];tauto. }
 have G2 := selector_46142_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have G3 := selector_46141_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have M0 := masked_46139_in_view choices phase previous inputs states view false G0.
 have M1 := masked_46138_in_view choices phase previous inputs states view ex1 G1.
 have M2 := masked_46136_in_view choices phase previous inputs states view (wb1 && ~~ex1) G2.
 have M3 := masked_46134_in_view choices phase previous inputs states view (~~ex1 && ~~wb1) G3.
 rewrite (or_46011_in_view choices phase previous inputs states view).
 rewrite (or_46135_in_view choices phase previous inputs states view).
 rewrite (or_46137_in_view choices phase previous inputs states view).
 rewrite M0 M1 M2 M3.
 exact (operand_fitted_forward_mux ex1 wb1 _ _ _).
Qed.
Print Assumptions left_forward_value_in_view.
Theorem right_forward_value_in_view choices phase previous inputs states
 (view:FV.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word, List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (FV.C.current_values (FV.view_state view)) = word) ->
 Store.acc (46010%num) (FV.C.current_values (FV.view_state view)) =
 low 64 (if ex2 then Store.acc (8017%num) (FV.C.current_values (FV.view_state view))
 else if wb2 then Store.acc (8025%num) (FV.C.current_values (FV.view_state view))
 else Store.acc (46090%num) (FV.C.current_values (FV.view_state view))).
Proof.
 move=> Values.
 have G0 := selector_46093_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have G1 : Store.acc (46006%num) (FV.C.current_values (FV.view_state view)) = [::ex2].
 { apply (Values (46006%num) (Fuint 1) [::ex2]). cbn[dut_operand_selector_frontier List.In];tauto. }
 have G2 := selector_46092_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have G3 := selector_46091_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values.
 have M0 := masked_46089_in_view choices phase previous inputs states view false G0.
 have M1 := masked_46088_in_view choices phase previous inputs states view ex2 G1.
 have M2 := masked_46086_in_view choices phase previous inputs states view (wb2 && ~~ex2) G2.
 have M3 := masked_46084_in_view choices phase previous inputs states view (~~ex2 && ~~wb2) G3.
 rewrite (or_46010_in_view choices phase previous inputs states view).
 rewrite (or_46085_in_view choices phase previous inputs states view).
 rewrite (or_46087_in_view choices phase previous inputs states view).
 rewrite M0 M1 M2 M3.
 exact (operand_fitted_forward_mux ex2 wb2 _ _ _).
Qed.
Print Assumptions right_forward_value_in_view.
