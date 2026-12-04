From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalNodeEquations LoFormalVerification LoVerification.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
Module CSRDuplicateSemantics.
Module C := LoCircuit.LoCircuit.
Module F := LoFormalExpr.LoFormalExpr.
Module N := LoFormalNodeEquations.LoFormalNodeEquations.
Module P := ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Module V := LoVerification.LoVerification.
Module Q := LoFormalVerification.LoFormalVerification.
Lemma identical_node_bodies choices phase path te store left right body :
 N.final_node_equation choices phase path te store left body ->
 N.final_node_equation choices phase path te store right body ->
 F.invalid_free body = true ->
 TE.vtyp left te = TE.vtyp right te /\ Store.acc left store = Store.acc right store.
Proof.
 move=> Left Right Free.
 have [LT LV] := P.node_legacy choices phase path te store left body Left Free.
 have [RT RV] := P.node_legacy choices phase path te store right body Right Free.
 split; [exact (Logic.eq_trans LT (Logic.eq_sym RT))|exact (Logic.eq_trans LV (Logic.eq_sym RV))].
Qed.
Lemma equal_zero_comparisons choices phase path te store left right a b :
 N.final_node_equation choices phase path te store left
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T a) (@Econst VarOrder.T (Fuint 1) [::false])) ->
 N.final_node_equation choices phase path te store right
  (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T b) (@Econst VarOrder.T (Fuint 1) [::false])) ->
 TE.vtyp a te = TE.vtyp b te -> Store.acc a store = Store.acc b store ->
 Store.acc left store = Store.acc right store.
Proof.
 move=> Left Right Types Values.
 have [_ LV] := P.node_legacy choices phase path te store left _ Left Logic.eq_refl.
 have [_ RV] := P.node_legacy choices phase path te store right _ Right Logic.eq_refl.
 rewrite LV RV !value_binary.
 cbn [LoFirrtl.type_of_fexpr]. rewrite Types !P.value_ref Values. reflexivity.
Qed.
Lemma expr_true_congr choices phase path root1 root2 ps ss state e1 e2 :
 F.invalid_free e1 = true -> F.invalid_free e2 = true ->
 LoFirrtl.type_of_fexpr e1 (V.complete_types (size ss) ss (C.type_env ps ss)) =
 LoFirrtl.type_of_fexpr e2 (V.complete_types (size ss) ss (C.type_env ps ss)) ->
 C.value e1 (C.current_values state) (V.complete_types (size ss) ss (C.type_env ps ss)) =
 C.value e2 (C.current_values state) (V.complete_types (size ss) ss (C.type_env ps ss)) ->
 (Q.expr_true choices phase path root1 ps ss e1 state <->
 Q.expr_true choices phase path root2 ps ss e2 state).
Proof.
 move=> Free1 Free2 Types Values.
 rewrite (Q.invalid_free_expr_true_iff_legacy choices phase path root1 ps ss e1 state Free1).
 rewrite (Q.invalid_free_expr_true_iff_legacy choices phase path root2 ps ss e2 state Free2).
 unfold V.expr_true. rewrite Types Values. reflexivity.
Qed.
Print Assumptions identical_node_bodies.
Print Assumptions equal_zero_comparisons.
Print Assumptions expr_true_congr.
End CSRDuplicateSemantics.
