From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module ImmediatePayloadNodeSemantics.
Lemma extract_node choices phase path te store sink source hi lo :
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Eprim_unop VarOrder.T (Uextr hi lo) (@Eref VarOrder.T source)) ->
 TE.vtyp sink te = Fuint (hi-lo+1) /\
 Store.acc sink store = extract hi lo (Store.acc source store).
Proof.
 intro Equation. have [Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 split; first exact Typed.
 change (Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint (hi-lo+1)) (extract hi lo (Store.acc source store))) in Value.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_extract _ _ _)) in Value. exact Value.
Qed.
Lemma cat_node choices phase path te store sink left right lw rw lword rword :
 LoFormalExpr.LoFormalExpr.invalid_free left = true -> LoFormalExpr.LoFormalExpr.invalid_free right = true ->
 LoFirrtl.type_of_fexpr left te = Fuint lw -> LoFirrtl.type_of_fexpr right te = Fuint rw ->
 LoCircuit.LoCircuit.value left store te = lword -> LoCircuit.LoCircuit.value right store te = rword ->
 size lword = lw -> size rword = rw ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink (@Eprim_binop VarOrder.T Bcat left right) ->
 TE.vtyp sink te = Fuint (lw+rw) /\ Store.acc sink store = cat rword lword.
Proof.
 intros FreeL FreeR TypeL TypeR ValueL ValueR SizeL SizeR Equation.
 have Free:LoFormalExpr.LoFormalExpr.invalid_free (@Eprim_binop VarOrder.T Bcat left right)=true by cbn; rewrite FreeL FreeR.
 have [Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Free.
 cbn [LoFirrtl.type_of_fexpr] in Typed, Value. rewrite TypeL TypeR in Typed, Value.
 split; first exact Typed.
 rewrite LoExpressionFacts.value_binary TypeL TypeR ValueL ValueR in Value.
 have Width:size (cat rword lword)=lw+rw by rewrite size_cat SizeR SizeL addnC.
 change (Store.acc sink store=LoCircuit.LoCircuit.fit (Fuint (lw+rw)) (cat rword lword)) in Value.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ Width) in Value. exact Value.
Qed.
Lemma literal_mux_node choices phase path te store sink condition width left right :
 size left = width -> size right = width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T condition) (@Econst VarOrder.T (Fuint width) left) (@Econst VarOrder.T (Fuint width) right)) ->
 TE.vtyp sink te = Fuint width /\ Store.acc sink store = (if ~~is_zero (Store.acc condition store) then left else right).
Proof.
 intros SizeL SizeR Equation.
 have [Typed Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typed, Value. rewrite maxnn in Typed, Value.
 split; first exact Typed.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value.
 rewrite Nat.max_id !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal SizeL SizeR !subnn !zext0 in Value.
 destruct (~~is_zero (Store.acc condition store)).
 - rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ SizeL) in Value. exact Value.
 - rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ SizeR) in Value. exact Value.
Qed.
Print Assumptions extract_node.
Print Assumptions cat_node.
Print Assumptions literal_mux_node.
End ImmediatePayloadNodeSemantics.
