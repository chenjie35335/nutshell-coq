From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts.
Module BooleanNodeZero.
Lemma fit_and_false word : LoCircuit.LoCircuit.fit(Fuint 1)(andB [::false] word)=[::false].
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 destruct word as [|bit tail]; first reflexivity.
 by rewrite andB_cons low_cons low0.
Qed.
Lemma fit_and_false_right word : LoCircuit.LoCircuit.fit(Fuint 1)(andB word [::false])=[::false].
Proof.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 destruct word as [|bit tail]; first reflexivity.
 by rewrite andB_cons andbF low_cons low0.
Qed.
Lemma and_zero choices phase path te store sink lhs rhs :
 TE.vtyp lhs te=Fuint 1 -> TE.vtyp rhs te=Fuint 1 ->
 (Store.acc lhs store=[::false] \/ Store.acc rhs store=[::false]) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=[::false].
Proof.
 intros LeftType RightType Zero Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.ebinop_op] in Value.
 rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 destruct Zero as [Left|Right].
 - rewrite Left fit_and_false in Value. exact Value.
 - rewrite Right fit_and_false_right in Value. exact Value.
Qed.
Lemma or_zero choices phase path te store sink lhs rhs :
 TE.vtyp lhs te=Fuint 1 -> TE.vtyp rhs te=Fuint 1 ->
 Store.acc lhs store=[::false] -> Store.acc rhs store=[::false] ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Bor (@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=[::false].
Proof.
 intros LeftType RightType Left Right Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Left Right in Value.
 change (Store.acc sink store=[::false]) in Value. exact Value.
Qed.
Lemma and_false_literal choices phase path te store sink lhs :
 TE.vtyp lhs te=Fuint 1 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T lhs)(@Econst VarOrder.T(Fuint 1)[::false])) ->
 Store.acc sink store=[::false].
Proof.
 intros LeftType Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite LeftType ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn [LoFirrtl.ebinop_op] in Value. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 change (Store.acc sink store=LoCircuit.LoCircuit.fit(Fuint 1)(andB(Store.acc lhs store)[::false])) in Value.
 rewrite fit_and_false_right in Value. exact Value.
Qed.
Print Assumptions and_false_literal.
Print Assumptions and_zero.
Print Assumptions or_zero.
End BooleanNodeZero.
