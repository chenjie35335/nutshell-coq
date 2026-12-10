From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone QueuePacketWriteSemantics MscratchInstructionFields.
Module DUTRawRegisterIndexSemantics.
Lemma extract_node choices phase path te store sink source hi lo :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Eprim_unop VarOrder.T (Uextr hi lo) (@Eref VarOrder.T source)) ->
 Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint (hi-lo+1)) (extract hi lo (Store.acc source store)).
Proof.
 intro Equation. have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 exact Value.
Qed.
Lemma zero_left_gate choices phase path te store sink cond source :
 TE.vtyp source te=Fuint 5 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Emux VarOrder.T (@Eref VarOrder.T cond) (@Econst VarOrder.T (Fuint 1) [::false]) (@Eref VarOrder.T source)) ->
 Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint 5) (if is_zero (Store.acc cond store) then Store.acc source store else zeros 5).
Proof.
 intros Typ Equation. have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change (Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint 5)
 (if ~~is_zero (Store.acc cond store) then zeros 5 else zext 0 (Store.acc source store))) in Value.
 rewrite zext0 in Value. destruct (is_zero (Store.acc cond store)); exact Value.
Qed.
Lemma zero_right_gate choices phase path te store sink cond source :
 TE.vtyp source te=Fuint 5 ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Emux VarOrder.T (@Eref VarOrder.T cond) (@Eref VarOrder.T source) (@Econst VarOrder.T (Fuint 1) [::false])) ->
 Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint 5) (if is_zero (Store.acc cond store) then zeros 5 else Store.acc source store).
Proof.
 intros Typ Equation. have [_ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value. cbn [LoFirrtl.type_of_fexpr] in Value. rewrite Typ in Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref in Value.
 change (Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint 5)
 (if ~~is_zero (Store.acc cond store) then zext 0 (Store.acc source store) else zeros 5)) in Value.
 rewrite zext0 in Value. destruct (is_zero (Store.acc cond store)); exact Value.
Qed.
Lemma extract_fit64 word hi lo : hi < 64 ->
 extract hi lo (LoCircuit.LoCircuit.fit (Fuint 64) word)=extract hi lo word.
Proof.
 intro Bound. have Bound':hi+1<=64 by rewrite addn1.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low /extract (low_low _ Bound'). reflexivity.
Qed.
Lemma checker_field_of_fitted word hi lo : hi<32 ->
 extract hi lo (MscratchInstructionFields.MscratchInstructionFields.checker_expression (LoCircuit.LoCircuit.fit (Fuint 64) word))=extract hi lo word.
Proof.
 intro Bound. rewrite (MscratchInstructionFields.MscratchInstructionFields.same_token_field _ _ _ Bound) ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_idempotent.
 apply extract_fit64. exact (ltn_trans Bound (erefl true : 32 < 64)).
Qed.
Print Assumptions zero_left_gate.
Print Assumptions zero_right_gate.
Print Assumptions checker_field_of_fitted.
End DUTRawRegisterIndexSemantics.
