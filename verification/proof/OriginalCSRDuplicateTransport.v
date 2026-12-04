From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalVerification LoVerification.
From NutProof Require Import NutCoreModel ActualFlatEdgeView ActualRegisterLane
 CSRDuplicateView CSRDuplicateTypes CSRDuplicateSemantics OriginalX0Assertion
 X0TypeEnvironment LoRootInstances LoExpressionFacts ParameterizedRFTransitionCone.
Module OriginalCSRDuplicateTransport.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module P := LoFormalVerification.LoFormalVerification.
Module A := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module D := CSRDuplicateView.CSRDuplicateView.
Module T := CSRDuplicateTypes.CSRDuplicateTypes.
Module X := X0TypeEnvironment.X0TypeEnvironment.
Module S := CSRDuplicateSemantics.CSRDuplicateSemantics.
Module E := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque lo_module_0_stmts.
(* These are conversion theorems, not proofs of the first assertion.
   They require an actual ordinary edge view; Initial settlement is not forged
   into that view. All source assertions remain explicit premises. *)
Lemma predicates_21_35 choices phase state :
 Store.acc (8658%num) (C.current_values state) = Store.acc (8686%num) (C.current_values state) ->
 (P.expr_true choices phase [::] (F.PropertyPredicate 21) lo_module_0_ports lo_module_0_stmts lo_assert_21_predicate state <->
 P.expr_true choices phase [::] (F.PropertyPredicate 35) lo_module_0_ports lo_module_0_stmts lo_assert_35_predicate state).
Proof.
 move=> Equal. apply S.expr_true_congr.
 - reflexivity.
 - reflexivity.
 - change (TE.vtyp (8658%num) X.canonical_types = TE.vtyp (8686%num) X.canonical_types).
   rewrite T.canonical_8658 T.canonical_8686. reflexivity.
 - change (Store.acc (8658%num) (C.current_values state) = Store.acc (8686%num) (C.current_values state)).
   exact Equal.
Qed.
Lemma enables_21_35 choices phase state :
 Store.acc (8659%num) (C.current_values state) = Store.acc (8687%num) (C.current_values state) ->
 (P.expr_true choices phase [::] (F.PropertyEnable 21) lo_module_0_ports lo_module_0_stmts lo_assert_21_enable state <->
 P.expr_true choices phase [::] (F.PropertyEnable 35) lo_module_0_ports lo_module_0_stmts lo_assert_35_enable state).
Proof.
 move=> Equal. apply S.expr_true_congr.
 - reflexivity.
 - reflexivity.
 - change (LoFirrtl.type_of_fexpr lo_assert_21_enable X.canonical_types =
     LoFirrtl.type_of_fexpr lo_assert_35_enable X.canonical_types).
   unfold lo_assert_21_enable, lo_assert_35_enable.
   cbn [LoFirrtl.type_of_fexpr]. rewrite T.canonical_8659 T.canonical_8687. reflexivity.
 - change (C.value lo_assert_21_enable (C.current_values state) X.canonical_types =
     C.value lo_assert_35_enable (C.current_values state) X.canonical_types).
   unfold lo_assert_21_enable, lo_assert_35_enable. rewrite !value_binary.
   cbn [LoFirrtl.type_of_fexpr]. rewrite T.canonical_8659 T.canonical_8687 !E.value_ref Equal.
   reflexivity.
Qed.
Theorem assert35_from_assert21_edge {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 lo_assert_backend_wbu_checker_assert_76_21 choices phase states ->
 lo_assert_backend_wbu_checker_assert_62_35 choices phase states.
Proof.
 move=> Source. have [Predicate Guard] := D.pair_21_35 view.
 unfold lo_assert_backend_wbu_checker_assert_76_21 in Source.
 have AtRoot := (proj1 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 21 choices phase lo_assert_21_enable lo_assert_21_predicate states
 x0_top_lookup x0_instance_free)) Source.
 rewrite (A.view_root view) in AtRoot.
 unfold lo_assert_backend_wbu_checker_assert_62_35.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 35 choices phase lo_assert_35_enable lo_assert_35_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite (A.view_root view). unfold P.local_property in *.
 move=> Enabled. apply (proj1 (predicates_21_35 choices phase (A.view_state view) Predicate)).
 apply AtRoot. exact ((proj2 (enables_21_35 choices phase (A.view_state view) Guard)) Enabled).
Qed.
Print Assumptions predicates_21_35.
Print Assumptions enables_21_35.
Print Assumptions assert35_from_assert21_edge.
Lemma predicates_22_34 choices phase state :
 Store.acc (8660%num) (C.current_values state) = Store.acc (8684%num) (C.current_values state) ->
 (P.expr_true choices phase [::] (F.PropertyPredicate 22) lo_module_0_ports lo_module_0_stmts lo_assert_22_predicate state <->
 P.expr_true choices phase [::] (F.PropertyPredicate 34) lo_module_0_ports lo_module_0_stmts lo_assert_34_predicate state).
Proof.
 move=> Equal. apply S.expr_true_congr.
 - reflexivity.
 - reflexivity.
 - change (TE.vtyp (8660%num) X.canonical_types = TE.vtyp (8684%num) X.canonical_types).
   rewrite T.canonical_8660 T.canonical_8684. reflexivity.
 - change (Store.acc (8660%num) (C.current_values state) = Store.acc (8684%num) (C.current_values state)).
   exact Equal.
Qed.
Lemma enables_22_34 choices phase state :
 Store.acc (8661%num) (C.current_values state) = Store.acc (8685%num) (C.current_values state) ->
 (P.expr_true choices phase [::] (F.PropertyEnable 22) lo_module_0_ports lo_module_0_stmts lo_assert_22_enable state <->
 P.expr_true choices phase [::] (F.PropertyEnable 34) lo_module_0_ports lo_module_0_stmts lo_assert_34_enable state).
Proof.
 move=> Equal. apply S.expr_true_congr.
 - reflexivity.
 - reflexivity.
 - change (LoFirrtl.type_of_fexpr lo_assert_22_enable X.canonical_types =
     LoFirrtl.type_of_fexpr lo_assert_34_enable X.canonical_types).
   unfold lo_assert_22_enable, lo_assert_34_enable.
   cbn [LoFirrtl.type_of_fexpr]. rewrite T.canonical_8661 T.canonical_8685. reflexivity.
 - change (C.value lo_assert_22_enable (C.current_values state) X.canonical_types =
     C.value lo_assert_34_enable (C.current_values state) X.canonical_types).
   unfold lo_assert_22_enable, lo_assert_34_enable. rewrite !value_binary.
   cbn [LoFirrtl.type_of_fexpr]. rewrite T.canonical_8661 T.canonical_8685 !E.value_ref Equal.
   reflexivity.
Qed.
Theorem assert34_from_assert22_edge {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 lo_assert_backend_wbu_checker_assert_75_22 choices phase states ->
 lo_assert_backend_wbu_checker_assert_63_34 choices phase states.
Proof.
 move=> Source. have [Predicate Guard] := D.pair_22_34 view.
 unfold lo_assert_backend_wbu_checker_assert_75_22 in Source.
 have AtRoot := (proj1 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 22 choices phase lo_assert_22_enable lo_assert_22_predicate states
 x0_top_lookup x0_instance_free)) Source.
 rewrite (A.view_root view) in AtRoot.
 unfold lo_assert_backend_wbu_checker_assert_63_34.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 34 choices phase lo_assert_34_enable lo_assert_34_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite (A.view_root view). unfold P.local_property in *.
 move=> Enabled. apply (proj1 (predicates_22_34 choices phase (A.view_state view) Predicate)).
 apply AtRoot. exact ((proj2 (enables_22_34 choices phase (A.view_state view) Guard)) Enabled).
Qed.
Print Assumptions predicates_22_34.
Print Assumptions enables_22_34.
Print Assumptions assert34_from_assert22_edge.
Lemma predicates_23_39 choices phase state :
 Store.acc (8662%num) (C.current_values state) = Store.acc (8694%num) (C.current_values state) ->
 (P.expr_true choices phase [::] (F.PropertyPredicate 23) lo_module_0_ports lo_module_0_stmts lo_assert_23_predicate state <->
 P.expr_true choices phase [::] (F.PropertyPredicate 39) lo_module_0_ports lo_module_0_stmts lo_assert_39_predicate state).
Proof.
 move=> Equal. apply S.expr_true_congr.
 - reflexivity.
 - reflexivity.
 - change (TE.vtyp (8662%num) X.canonical_types = TE.vtyp (8694%num) X.canonical_types).
   rewrite T.canonical_8662 T.canonical_8694. reflexivity.
 - change (Store.acc (8662%num) (C.current_values state) = Store.acc (8694%num) (C.current_values state)).
   exact Equal.
Qed.
Lemma enables_23_39 choices phase state :
 Store.acc (8663%num) (C.current_values state) = Store.acc (8695%num) (C.current_values state) ->
 (P.expr_true choices phase [::] (F.PropertyEnable 23) lo_module_0_ports lo_module_0_stmts lo_assert_23_enable state <->
 P.expr_true choices phase [::] (F.PropertyEnable 39) lo_module_0_ports lo_module_0_stmts lo_assert_39_enable state).
Proof.
 move=> Equal. apply S.expr_true_congr.
 - reflexivity.
 - reflexivity.
 - change (LoFirrtl.type_of_fexpr lo_assert_23_enable X.canonical_types =
     LoFirrtl.type_of_fexpr lo_assert_39_enable X.canonical_types).
   unfold lo_assert_23_enable, lo_assert_39_enable.
   cbn [LoFirrtl.type_of_fexpr]. rewrite T.canonical_8663 T.canonical_8695. reflexivity.
 - change (C.value lo_assert_23_enable (C.current_values state) X.canonical_types =
     C.value lo_assert_39_enable (C.current_values state) X.canonical_types).
   unfold lo_assert_23_enable, lo_assert_39_enable. rewrite !value_binary.
   cbn [LoFirrtl.type_of_fexpr]. rewrite T.canonical_8663 T.canonical_8695 !E.value_ref Equal.
   reflexivity.
Qed.
Theorem assert39_from_assert23_edge {choices phase previous inputs states}
 (view : A.edge_view choices phase previous inputs states) :
 lo_assert_backend_wbu_checker_assert_74_23 choices phase states ->
 lo_assert_backend_wbu_checker_assert_58_39 choices phase states.
Proof.
 move=> Source. have [Predicate Guard] := D.pair_23_39 view.
 unfold lo_assert_backend_wbu_checker_assert_74_23 in Source.
 have AtRoot := (proj1 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 23 choices phase lo_assert_23_enable lo_assert_23_predicate states
 x0_top_lookup x0_instance_free)) Source.
 rewrite (A.view_root view) in AtRoot.
 unfold lo_assert_backend_wbu_checker_assert_58_39.
 apply (proj2 (instance_free_all_instances_at_root (0%num) [::lo_module_0]
 lo_module_0_ports lo_module_0_stmts 39 choices phase lo_assert_39_enable lo_assert_39_predicate states
 x0_top_lookup x0_instance_free)).
 rewrite (A.view_root view). unfold P.local_property in *.
 move=> Enabled. apply (proj1 (predicates_23_39 choices phase (A.view_state view) Predicate)).
 apply AtRoot. exact ((proj2 (enables_23_39 choices phase (A.view_state view) Guard)) Enabled).
Qed.
Print Assumptions predicates_23_39.
Print Assumptions enables_23_39.
Print Assumptions assert39_from_assert23_edge.
End OriginalCSRDuplicateTransport.
