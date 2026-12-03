From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTOperandSelectors DUTOperandSelectorView DUTISUOperandFrontier ActualFlatEdgeView.
Module SC := ActualFlatEdgeView.ActualFlatEdgeView.
Theorem selector_frontiers_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 WFV.frontier_facts (SC.view_types view) (SC.C.current_values (SC.view_state view))
 (dut_operand_selector_frontier ex1 wb1 ex2 wb2).
Proof.
 move=> Values. apply List.Forall_forall. move=> [identifier [typ word]] Member.
 split; last exact (Values identifier typ word Member).
 have Frontier := isu_operand_frontier_types_in_view choices phase previous inputs states view.
 have T id0 ty0 : List.In (id0,ty0) isu_operand_frontier_type_frontier -> TE.vtyp id0 (SC.view_types view) = ty0.
 { move=> M. exact (proj1 (List.Forall_forall _ _) Frontier (id0,ty0) M). }
 cbn[dut_operand_selector_frontier List.In] in Member.
 repeat destruct Member as [Equal|Member]; try contradiction; inversion Equal; subst; cbn.
 all: first [apply (selector_flag_types_in_view choices phase previous inputs states view); cbn[selector_flag_targets List.In];tauto |
 apply T; cbn[isu_operand_frontier_type_frontier List.In];tauto].
Qed.
Print Assumptions selector_frontiers_in_view.
Theorem selector_46144_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 Store.acc (46144%num) (SC.C.current_values (SC.view_state view)) = [::false].
Proof.
 move=> Values.
 exact (proj2 (selector_46144_value choices phase [::] _ _ ex1 wb1 ex2 wb2
 (selector_frontiers_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values)
 (selector_equations_in_view choices phase previous inputs states view))).
Qed.
Print Assumptions selector_46144_in_view.
Theorem selector_46142_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 Store.acc (46142%num) (SC.C.current_values (SC.view_state view)) = [::wb1 && ~~ex1].
Proof.
 move=> Values.
 exact (proj2 (selector_46142_value choices phase [::] _ _ ex1 wb1 ex2 wb2
 (selector_frontiers_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values)
 (selector_equations_in_view choices phase previous inputs states view))).
Qed.
Print Assumptions selector_46142_in_view.
Theorem selector_46141_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 Store.acc (46141%num) (SC.C.current_values (SC.view_state view)) = [::~~ex1 && ~~wb1].
Proof.
 move=> Values.
 exact (proj2 (selector_46141_value choices phase [::] _ _ ex1 wb1 ex2 wb2
 (selector_frontiers_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values)
 (selector_equations_in_view choices phase previous inputs states view))).
Qed.
Print Assumptions selector_46141_in_view.
Theorem selector_46146_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 Store.acc (46146%num) (SC.C.current_values (SC.view_state view)) = [::false].
Proof.
 move=> Values.
 exact (proj2 (selector_46146_value choices phase [::] _ _ ex1 wb1 ex2 wb2
 (selector_frontiers_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values)
 (selector_equations_in_view choices phase previous inputs states view))).
Qed.
Print Assumptions selector_46146_in_view.
Theorem selector_46093_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 Store.acc (46093%num) (SC.C.current_values (SC.view_state view)) = [::false].
Proof.
 move=> Values.
 exact (proj2 (selector_46093_value choices phase [::] _ _ ex1 wb1 ex2 wb2
 (selector_frontiers_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values)
 (selector_equations_in_view choices phase previous inputs states view))).
Qed.
Print Assumptions selector_46093_in_view.
Theorem selector_46092_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 Store.acc (46092%num) (SC.C.current_values (SC.view_state view)) = [::wb2 && ~~ex2].
Proof.
 move=> Values.
 exact (proj2 (selector_46092_value choices phase [::] _ _ ex1 wb1 ex2 wb2
 (selector_frontiers_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values)
 (selector_equations_in_view choices phase previous inputs states view))).
Qed.
Print Assumptions selector_46092_in_view.
Theorem selector_46091_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 Store.acc (46091%num) (SC.C.current_values (SC.view_state view)) = [::~~ex2 && ~~wb2].
Proof.
 move=> Values.
 exact (proj2 (selector_46091_value choices phase [::] _ _ ex1 wb1 ex2 wb2
 (selector_frontiers_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values)
 (selector_equations_in_view choices phase previous inputs states view))).
Qed.
Print Assumptions selector_46091_in_view.
Theorem selector_46095_in_view choices phase previous inputs states
 (view:SC.edge_view choices phase previous inputs states) ex1 wb1 ex2 wb2 :
 (forall identifier typ word,
 List.In (identifier,(typ,word)) (dut_operand_selector_frontier ex1 wb1 ex2 wb2) ->
 Store.acc identifier (SC.C.current_values (SC.view_state view)) = word) ->
 Store.acc (46095%num) (SC.C.current_values (SC.view_state view)) = [::false].
Proof.
 move=> Values.
 exact (proj2 (selector_46095_value choices phase [::] _ _ ex1 wb1 ex2 wb2
 (selector_frontiers_in_view choices phase previous inputs states view ex1 wb1 ex2 wb2 Values)
 (selector_equations_in_view choices phase previous inputs states view))).
Qed.
Print Assumptions selector_46095_in_view.
