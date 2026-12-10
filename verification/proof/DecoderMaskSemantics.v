From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module DecoderMaskSemantics.
Lemma band_literal_node choices phase path te store sink source width mask_width mask :
 mask_width <= width -> size mask=mask_width -> TE.vtyp source te=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T source) (@Econst VarOrder.T (Fuint mask_width) mask)) ->
 TE.vtyp sink te=Fuint width /\
 Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint width) (andB (Store.acc source store) (zext (width-mask_width) mask)).
Proof.
 intros Bound MaskWidth Typ Equation.
 have [ResultType Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in ResultType,Value.
 rewrite Typ in ResultType,Value.
 rewrite LoExpressionFacts.value_binary in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn [LoFirrtl.ebinop_op] in Value.
 rewrite (maxn_idPl Bound) MaskWidth !subnn !zext0 in Value.
 rewrite (maxn_idPl Bound) in ResultType.
 exact (conj ResultType Value).
Qed.
Lemma equal_literal_node choices phase path te store sink source width literal_width literal :
 literal_width <= width -> size literal=literal_width -> size (Store.acc source store)=width -> TE.vtyp source te=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint literal_width) literal) (@Eref VarOrder.T source)) ->
 Store.acc sink store=[::zext (width-literal_width) literal == Store.acc source store].
Proof.
 intros Bound LiteralWidth SourceWidth Typ Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite LoExpressionFacts.value_binary in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 rewrite LiteralWidth subnn zext0 in Value.
 rewrite LiteralWidth SourceWidth (maxn_idPr Bound) subnn zext0 in Value.
 exact Value.
Qed.
Print Assumptions band_literal_node.
Print Assumptions equal_literal_node.
End DecoderMaskSemantics.
