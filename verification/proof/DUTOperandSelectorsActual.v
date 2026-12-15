From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import ActualFlatEdgeView DUTOperandSelectorGeneral DUTOperandSelectorGeneralView.
Module DUTOperandSelectorsActual.


(* The booleans below are witnessed by actual circuit fields, not supplied
   as an independent operand or forwarding hypothesis. *)
Theorem actual_selectors {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 exists kind1 ex1 wb1 kind2 ex2 wb2,
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_frontier kind1 ex1 wb1) /\
 ValueFlowCertificates.ValueFlowCertificates.frontier_facts (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)
 (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view)) (NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_frontier kind2 ex2 wb2) /\
 Store.acc (46144%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::kind1] /\
 Store.acc (46142%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::wb1 && ~~ex1] /\
 Store.acc (46141%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::(~~kind1 && ~~ex1) && ~~wb1] /\
 Store.acc (46093%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::kind2] /\
 Store.acc (46092%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::wb2 && ~~ex2] /\
 Store.acc (46091%num) (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.C.current_values (NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_state view))=[::(~~kind2 && ~~ex2) && ~~wb2].
Proof.
 have [k1 [e1 [w1 [k2 [e2 [w2 [Left Right]]]]]]] :=
 DUTOperandSelectorGeneralView.DUTOperandSelectorGeneralView.actual_frontiers view.
 have LE := NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.left_equations_in_view choices phase previous inputs states view.
 have RE := NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.right_equations_in_view choices phase previous inputs states view.
 have [_ S0] := NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.selector_46144_value choices phase [::] _ _ k1 e1 w1 Left LE.
 have [_ S1] := NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.selector_46142_value choices phase [::] _ _ k1 e1 w1 Left LE.
 have [_ S2] := NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.selector_46141_value choices phase [::] _ _ k1 e1 w1 Left LE.
 have [_ S3] := NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.selector_46093_value choices phase [::] _ _ k2 e2 w2 Right RE.
 have [_ S4] := NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.selector_46092_value choices phase [::] _ _ k2 e2 w2 Right RE.
 have [_ S5] := NutProof.DUTOperandSelectorGeneral.DUTOperandSelectorGeneral.selector_46091_value choices phase [::] _ _ k2 e2 w2 Right RE.
 exists k1,e1,w1,k2,e2,w2. repeat split; assumption.
Qed.
Print Assumptions actual_selectors.
End DUTOperandSelectorsActual.
