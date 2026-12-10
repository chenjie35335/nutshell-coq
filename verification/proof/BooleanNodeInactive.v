From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone LoExpressionFacts DecoderMaskProjection.
Module BooleanNodeInactive.
Lemma fit_and_inactive lhs rhs : is_zero lhs=true ->
 LoCircuit.LoCircuit.fit(Fuint 1)(andB lhs rhs)=[::false].
Proof.
 intros Zero.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Head:low 1 lhs=[::false].
 { destruct lhs as [|bit tail]; first reflexivity.
   rewrite is_zero_cons in Zero. move/andP:Zero=>[/eqP Same _]. subst bit.
   by rewrite low_cons low0. }
 rewrite Head. destruct rhs as [|bit tail]; by rewrite ?low_cons ?low_nil ?low0.
Qed.
Lemma and_inactive choices phase path te store sink lhs rhs :
 TE.vtyp lhs te=Fuint 1 -> TE.vtyp rhs te=Fuint 1 ->
 is_zero(Store.acc lhs store)=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=[::false].
Proof.
 intros LeftType RightType Inactive Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 rewrite value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite LeftType RightType !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.ebinop_op] in Value. rewrite ?maxnn ?Nat.max_id ?subnn ?zext0 in Value.
 rewrite (fit_and_inactive _ _ Inactive) in Value. exact Value.
Qed.
Print Assumptions and_inactive.
End BooleanNodeInactive.
