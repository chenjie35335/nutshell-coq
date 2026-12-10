From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module DecoderPrioritySemantics.
Lemma mux_constant_reference choices phase path te store sink cond tail width literal_width literal tag rest :
 literal_width<=width -> size literal=literal_width ->
 zext (width-literal_width) literal=from_nat width tag ->
 TE.vtyp tail te=Fuint width -> Store.acc tail store=from_nat width rest ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T cond) (@Econst VarOrder.T (Fuint literal_width) literal) (@Eref VarOrder.T tail)) ->
 TE.vtyp sink te=Fuint width /\ Store.acc sink store=from_nat width (if is_zero (Store.acc cond store) then rest else tag).
Proof.
 intros Bound LiteralSize Padded TailType TailValue Equation.
 have [Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typ,Value. rewrite TailType in Typ,Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite TailType in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 rewrite (maxn_idPr Bound) in Typ,Value.
 rewrite LiteralSize !subnn !zext0 in Value.
 have Max:Nat.max literal_width width=width.
 { apply Nat.max_r. exact/leP. }
 rewrite Max subnn zext0 in Value.
 rewrite Padded TailValue in Value.
 split; first exact Typ.
 destruct (is_zero (Store.acc cond store)); cbn [negb] in Value; rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_from_nat _ _)) in Value; exact Value.
Qed.
Print Assumptions mux_constant_reference.
End DecoderPrioritySemantics.
