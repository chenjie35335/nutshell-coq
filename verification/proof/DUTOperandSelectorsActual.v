From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTOperandSelectorGeneral DUTOperandSelectorGeneralView.
Module DUTOperandSelectorsActual.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module G := DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.
(* The booleans below are witnessed by actual circuit fields, not supplied
   as an independent operand or forwarding hypothesis. *)
Theorem actual_selectors {choices phase previous inputs states}
 (view:V.edge_view choices phase previous inputs states) :
 exists kind1 ex1 wb1 kind2 ex2 wb2,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (V.view_types view)
 (V.C.current_values (V.view_state view)) (G.left_frontier kind1 ex1 wb1) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (V.view_types view)
 (V.C.current_values (V.view_state view)) (G.right_frontier kind2 ex2 wb2) /\
 Store.acc (46144%num) (V.C.current_values (V.view_state view))=[::kind1] /\
 Store.acc (46142%num) (V.C.current_values (V.view_state view))=[::wb1 && ~~ex1] /\
 Store.acc (46141%num) (V.C.current_values (V.view_state view))=[::(~~kind1 && ~~ex1) && ~~wb1] /\
 Store.acc (46093%num) (V.C.current_values (V.view_state view))=[::kind2] /\
 Store.acc (46092%num) (V.C.current_values (V.view_state view))=[::wb2 && ~~ex2] /\
 Store.acc (46091%num) (V.C.current_values (V.view_state view))=[::(~~kind2 && ~~ex2) && ~~wb2].
Proof.
 have [k1 [e1 [w1 [k2 [e2 [w2 [Left Right]]]]]]] :=
 DUTOperandSelectorGeneralView.DUTOperandSelectorGeneralView.actual_frontiers view.
 have LE := G.left_equations_in_view choices phase previous inputs states view.
 have RE := G.right_equations_in_view choices phase previous inputs states view.
 have [_ S0] := G.selector_46144_value choices phase [::] _ _ k1 e1 w1 Left LE.
 have [_ S1] := G.selector_46142_value choices phase [::] _ _ k1 e1 w1 Left LE.
 have [_ S2] := G.selector_46141_value choices phase [::] _ _ k1 e1 w1 Left LE.
 have [_ S3] := G.selector_46093_value choices phase [::] _ _ k2 e2 w2 Right RE.
 have [_ S4] := G.selector_46092_value choices phase [::] _ _ k2 e2 w2 Right RE.
 have [_ S5] := G.selector_46091_value choices phase [::] _ _ k2 e2 w2 Right RE.
 exists k1,e1,w1,k2,e2,w2. repeat split; assumption.
Qed.
Print Assumptions actual_selectors.
End DUTOperandSelectorsActual.
