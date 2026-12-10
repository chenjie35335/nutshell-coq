From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module ScalarNodeProjection.
Lemma constant_node choices phase path te store sink width literal :
 size literal=width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Econst VarOrder.T(Fuint width)literal) ->
 TE.vtyp sink te=Fuint width /\ Store.acc sink store=literal.
Proof.
 intros LiteralSize Equation.
 have [Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy
 choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typ,Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal LiteralSize subnn zext0 in Value.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ LiteralSize) in Value.
 exact(conj Typ Value).
Qed.
Lemma reference_node choices phase path te store sink source width :
 TE.vtyp source te=Fuint width -> size(Store.acc source store)=width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eref VarOrder.T source) ->
 TE.vtyp sink te=Fuint width /\ Store.acc sink store=Store.acc source store.
Proof.
 intros SourceType SourceSize Equation.
 have [Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy
 choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typ,Value. rewrite SourceType in Typ,Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ SourceSize) in Value.
 exact(conj Typ Value).
Qed.
Print Assumptions constant_node.
Print Assumptions reference_node.
End ScalarNodeProjection.
