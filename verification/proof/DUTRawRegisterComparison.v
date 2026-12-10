From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module DUTRawRegisterComparison.
Lemma neq_two_node choices phase path te store sink source :
 TE.vtyp source te=Fuint 2 -> size (Store.acc source store) = 2 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T (Bcomp Bneq) (@Eref VarOrder.T source) (@Econst VarOrder.T (Fuint 2) [::true;true])) ->
 Store.acc sink store=[:: ~~(Store.acc source store == [::true;true])].
Proof.
 intros Typ Width Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite LoExpressionFacts.value_binary in Value. cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal in Value.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp] in Value.
 rewrite Width /= !zext0 in Value.
 exact Value.
Qed.
Print Assumptions neq_two_node.
End DUTRawRegisterComparison.
