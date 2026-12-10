From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module ImmediateLookupNodeSemantics.
Lemma reference64 choices phase path te store sink source :
 TE.vtyp source te=Fuint 64 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Eref VarOrder.T source) ->
 TE.vtyp sink te=Fuint 64 /\ Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc source store).
Proof.
 intros Typ Equation.
 have [Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typed,Value. rewrite Typ in Typed,Value. exact (conj Typed Value).
Qed.
Lemma mux64 choices phase path te store sink guard left right enabled :
 TE.vtyp left te=Fuint 64 -> TE.vtyp right te=Fuint 64 -> Store.acc guard store=[::enabled] ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 TE.vtyp sink te=Fuint 64 /\ Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint 64) (if enabled then Store.acc left store else Store.acc right store).
Proof.
 intros LT RT Guard Equation.
 have [Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typed,Value. rewrite LT RT in Typed,Value.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 (@Eref VarOrder.T guard) (@Eref VarOrder.T left) (@Eref VarOrder.T right) store te LT RT) in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 split; first exact Typed. destruct enabled; exact Value.
Qed.
Lemma literal_mask64 choices phase path te store sink guard literal enabled :
 size literal=64 -> Store.acc guard store=[::enabled] ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T guard) (@Econst VarOrder.T (Fuint 64) literal) (@Econst VarOrder.T (Fuint 1) [::false])) ->
 TE.vtyp sink te=Fuint 64 /\ Store.acc sink store=(if enabled then LoCircuit.LoCircuit.fit (Fuint 64) literal else zeros 64).
Proof.
 intros Width Guard Equation.
 have [Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 split; first exact Typed.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal Width in Value.
 destruct enabled; cbn [is_zero] in Value; rewrite ?zext0 in Value; exact Value.
Qed.
Print Assumptions reference64.
Print Assumptions mux64.
Print Assumptions literal_mask64.
End ImmediateLookupNodeSemantics.
