From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module DecoderEqualitySemantics.
Lemma equal_right_literal_node choices phase path te store sink source width literal_width literal :
 literal_width<=width -> size literal=literal_width -> size (Store.acc source store)=width -> TE.vtyp source te=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T source) (@Econst VarOrder.T (Fuint literal_width) literal)) ->
 Store.acc sink store=[::Store.acc source store == zext (width-literal_width) literal].
Proof.
 intros Bound LiteralWidth SourceWidth Typ Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite LoExpressionFacts.value_binary in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 rewrite LiteralWidth subnn zext0 in Value.
 rewrite SourceWidth LiteralWidth (maxn_idPl Bound) subnn zext0 in Value. exact Value.
Qed.
Print Assumptions equal_right_literal_node.
End DecoderEqualitySemantics.
