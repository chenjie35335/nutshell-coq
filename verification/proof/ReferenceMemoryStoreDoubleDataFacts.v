From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require ParameterizedRFTransitionCone.
Module ReferenceMemoryStoreDoubleDataFacts.
Lemma extract_fit64 word:extract 63 0(LoCircuit.LoCircuit.fit(Fuint 64)word)=LoCircuit.LoCircuit.fit(Fuint 64)word.
Proof.
 have X:extract 63 0 word=low 64 word.
 { unfold extract. change(high 64(low 64 word)=low 64 word). rewrite -{1}(size_low 64 word). exact(high_size _). }
 change(high 64(low 64(LoCircuit.LoCircuit.fit(Fuint 64)word))=LoCircuit.LoCircuit.fit(Fuint 64)word).
 rewrite -{1}(size_low 64(LoCircuit.LoCircuit.fit(Fuint 64)word)) high_size.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low(low_low _ (erefl true:64<=64)). reflexivity.
Qed.
Lemma reference choices phase path te store sink source:
 TE.vtyp source te=Fuint 64 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Eref VarOrder.T source) ->
 Store.acc sink store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc source store).
Proof.
 move=>Typ Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Node(erefl true).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite Typ ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value. exact Value.
Qed.
Lemma mux64 choices phase path te store sink guard lhs rhs take_left:
 TE.vtyp lhs te=Fuint 64 ->TE.vtyp rhs te=Fuint 64 ->is_zero(Store.acc guard store)= ~~take_left ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc(if take_left then lhs else rhs)store).
Proof.
 move=>LT RT Guard Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Node(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux64 in Value;try (cbn[LoFirrtl.type_of_fexpr];assumption).
 cbn[LoFirrtl.type_of_fexpr]in Value. rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 destruct take_left;exact Value.
Qed.
Lemma mux_tail32 choices phase path te store sink guard lhs rhs:
 TE.vtyp lhs te=Fuint 32 ->TE.vtyp rhs te=Fuint 64 ->is_zero(Store.acc guard store)=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink(@Emux VarOrder.T(@Eref VarOrder.T guard)(@Eref VarOrder.T lhs)(@Eref VarOrder.T rhs)) ->
 Store.acc sink store=LoCircuit.LoCircuit.fit(Fuint 64)(Store.acc rhs store).
Proof.
 move=>LT RT Guard Node. have[_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Node(erefl true).
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn[LoFirrtl.type_of_fexpr]in Value.
 rewrite LT RT !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref Guard in Value.
 change(Store.acc sink store=LoCircuit.LoCircuit.fit(Fuint 64)(zext 0(Store.acc rhs store)))in Value.
 rewrite zext0 in Value. exact Value.
Qed.
End ReferenceMemoryStoreDoubleDataFacts.
