From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import NutCoreModel DUTAdd64Cone OriginalX0Assertion DUTComparisonCore DUTComparisonSelection.
From NutProof Require DUTComparisonNodeBindings ReferenceRFIndexedRead.
Module DUTComparisonNodeEvaluation.



Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.pending LoCircuit.LoCircuit.type_env TE.vtyp.
Lemma equation {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) n st:
 n<size NutProof.DUTComparisonNodeBindings.DUTComparisonNodeBindings.statements ->nth (@Sskip VarOrder.T) NutProof.DUTComparisonNodeBindings.DUTComparisonNodeBindings.statements n=st ->
 dut_add64_node_equation choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) st.
Proof.
 move=>Bound Select. have Member:List.In st(LoCircuit.LoCircuit.pending lo_module_0_stmts).
 { apply NutProof.DUTComparisonNodeBindings.DUTComparisonNodeBindings.pending. rewrite -Select. exact(nth_list_member _ (@Sskip VarOrder.T) NutProof.DUTComparisonNodeBindings.DUTComparisonNodeBindings.statements n Bound). }
 have Tag:ActualSelectedNodeEquations.ActualSelectedNodeEquations.is_node st=true.
 { rewrite -Select. apply (LoFormalNodeEquations.LoFormalNodeEquations.all_list_member _ _ _ _ NutProof.DUTComparisonNodeBindings.DUTComparisonNodeBindings.source_nodes). exact(nth_list_member _ (@Sskip VarOrder.T)NutProof.DUTComparisonNodeBindings.DUTComparisonNodeBindings.statements n Bound). }
 destruct st;try discriminate Tag.
 exact(NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_nodes view _ _ Member).
Qed.
Lemma core_equations {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 DUTComparisonCore.DUTComparisonCore.equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 constructor;first exact(equation view 0 lo_module_0_stmt_17007 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 1 lo_module_0_stmt_17008 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 2 lo_module_0_stmt_17009 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 3 lo_module_0_stmt_17010 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 4 lo_module_0_stmt_17011 Logic.eq_refl Logic.eq_refl).
 constructor.
Qed.
Lemma selection_equations {choices phase previous inputs states}(view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states):
 DUTComparisonSelection.DUTComparisonSelection.equations choices phase [::](NutProof.ActualFlatEdgeView.ActualFlatEdgeView.view_types view)(NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view).
Proof.
 constructor;first exact(equation view 5 lo_module_0_stmt_17028 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 6 lo_module_0_stmt_17031 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 7 lo_module_0_stmt_17032 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 8 lo_module_0_stmt_17041 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 9 lo_module_0_stmt_17042 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 10 lo_module_0_stmt_17043 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 11 lo_module_0_stmt_17044 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 12 lo_module_0_stmt_17045 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 13 lo_module_0_stmt_17046 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 14 lo_module_0_stmt_17047 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 15 lo_module_0_stmt_17048 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 16 lo_module_0_stmt_17049 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 17 lo_module_0_stmt_17050 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 18 lo_module_0_stmt_17051 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 19 lo_module_0_stmt_17052 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 20 lo_module_0_stmt_17053 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 21 lo_module_0_stmt_17054 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 22 lo_module_0_stmt_17055 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 23 lo_module_0_stmt_17061 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 24 lo_module_0_stmt_17066 Logic.eq_refl Logic.eq_refl).
 constructor;first exact(equation view 25 lo_module_0_stmt_17139 Logic.eq_refl Logic.eq_refl).
 constructor.
Qed.
Print Assumptions core_equations.
Print Assumptions selection_equations.
End DUTComparisonNodeEvaluation.
