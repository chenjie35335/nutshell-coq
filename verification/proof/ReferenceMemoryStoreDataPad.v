From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require ParameterizedRFTransitionCone LoExpressionFacts.
Module ReferenceMemoryStoreDataPad.
Lemma mux_left choices phase path te store sink guard lhs rhs width:
 width<=64 ->TE.vtyp lhs te=Fuint width ->TE.vtyp rhs te=Fuint 64 ->is_zero(Store.acc guard store)=false ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=LoCircuit.LoCircuit.fit(Fuint 64)(zext(64-width)(Store.acc lhs store)).
Proof.
 move=>Bound LT RT Guard Node.
 have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Node(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 have Max:Nat.max width 64=64 by apply Nat.max_r;apply/leP;exact Bound.
 rewrite(maxn_idPr Bound)Max in Value. exact Value.
Qed.
End ReferenceMemoryStoreDataPad.
