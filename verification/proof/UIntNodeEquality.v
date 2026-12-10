From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import LoExpressionFacts ParameterizedRFTransitionCone.
Module UIntNodeEquality.
Module C:=LoCircuit.LoCircuit.
Lemma equal_value_compare te store left right width :
 TE.vtyp left te=Fuint width -> TE.vtyp right te=Fuint width ->
 Store.acc left store=Store.acc right store ->
 C.value (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) store te=[::true].
Proof.
 move=> Left Right Equal.
 rewrite value_binary. cbv beta iota zeta delta [LoFirrtl.type_of_fexpr].
 rewrite Left Right !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref.
 cbn [LoFirrtl.ebinop_op LoFirrtl.binop_bcmp].
 rewrite Equal maxnn subnn !zext0 eqxx. reflexivity.
Qed.
Theorem equal_node choices phase path te store sink left right width :
 TE.vtyp left te=Fuint width -> TE.vtyp right te=Fuint width ->
 Store.acc left store=Store.acc right store ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Eref VarOrder.T left) (@Eref VarOrder.T right)) ->
 Store.acc sink store=[::true].
Proof.
 move=> Left Right Equal Equation.
 have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation erefl.
 have Evaluation:=equal_value_compare te store left right width Left Right Equal.
 rewrite Evaluation in Value. exact Value.
Qed.
Print Assumptions equal_value_compare.
Print Assumptions equal_node.
End UIntNodeEquality.
