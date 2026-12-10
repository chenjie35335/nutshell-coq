From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import ParameterizedRFTransitionCone.
Module DecoderPriorityProjection.
Lemma low_zext_any n padding word : low n(zext padding word)=low n word.
Proof.
 elim:n word=>[word|n IH word]; first by rewrite !low0.
 destruct word as [|bit tail].
 - by rewrite zext_nil low_zeros low_nil.
 - by rewrite zext_cons !low_cons IH.
Qed.
Lemma padded_size width source_width word :
 source_width<=width -> size word=source_width -> size(zext(width-source_width)word)=width.
Proof. intros Bound Size. rewrite size_zext Size. exact (subnKC Bound). Qed.
Lemma mux_constant_reference_low choices phase path te store sink cond tail
 tail_width literal_width width literal n :
 maxn literal_width tail_width=width -> Nat.max literal_width tail_width=width ->
 size literal=literal_width -> TE.vtyp tail te=Fuint tail_width -> size(Store.acc tail store)=tail_width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T cond) (@Econst VarOrder.T(Fuint literal_width)literal) (@Eref VarOrder.T tail)) ->
 TE.vtyp sink te=Fuint width /\ size(Store.acc sink store)=width /\
 low n(Store.acc sink store)=
 if is_zero(Store.acc cond store) then low n(Store.acc tail store) else low n literal.
Proof.
 intros MaxSS MaxNat LiteralSize TailType TailSize Equation.
 have [Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Logic.eq_refl.
 cbn [LoFirrtl.type_of_fexpr] in Typ, Value. rewrite TailType MaxSS in Typ, Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 cbn [LoFirrtl.type_of_fexpr] in Value. rewrite TailType in Value.
 rewrite !ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_literal MaxNat LiteralSize subnn zext0 in Value.
 have LiteralBound:literal_width<=width by rewrite -MaxSS; exact(leq_maxl _ _).
 have TailBound:tail_width<=width by rewrite -MaxSS; exact(leq_maxr _ _).
 have LiteralPadded:=padded_size width literal_width literal LiteralBound LiteralSize.
 have TailPadded:=padded_size width tail_width (Store.acc tail store) TailBound TailSize.
 split; first exact Typ. split.
 - rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
 - rewrite Value. destruct (is_zero(Store.acc cond store)); cbn [negb].
   + rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ TailPadded).
     exact(low_zext_any _ _ _).
   + rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ LiteralPadded).
     exact(low_zext_any _ _ _).
Qed.
Lemma mux_low choices phase path te store sink cond left right
 left_width right_width width left_word right_word n :
 maxn left_width right_width=width -> Nat.max left_width right_width=width ->
 LoFirrtl.type_of_fexpr left te=Fuint left_width ->
 LoFirrtl.type_of_fexpr right te=Fuint right_width ->
 LoCircuit.LoCircuit.value left store te=left_word ->
 LoCircuit.LoCircuit.value right store te=right_word ->
 size left_word=left_width -> size right_word=right_width ->
 LoFormalExpr.LoFormalExpr.invalid_free (@Emux VarOrder.T (@Eref VarOrder.T cond) left right)=true ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store sink
 (@Emux VarOrder.T (@Eref VarOrder.T cond) left right) ->
 TE.vtyp sink te=Fuint width /\ size(Store.acc sink store)=width /\
 low n(Store.acc sink store)=
 if is_zero(Store.acc cond store) then low n right_word else low n left_word.
Proof.
 intros MaxSS MaxNat LeftType RightType LeftValue RightValue LeftSize RightSize Free Equation.
 have [Typ Value]:=ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.node_legacy choices phase path te store sink _ Equation Free.
 cbn [LoFirrtl.type_of_fexpr] in Typ, Value. rewrite LeftType RightType MaxSS in Typ, Value.
 rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_mux in Value.
 rewrite LeftType RightType LeftValue RightValue
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.value_ref MaxNat in Value.
 have LeftBound:left_width<=width by rewrite -MaxSS; exact(leq_maxl _ _).
 have RightBound:right_width<=width by rewrite -MaxSS; exact(leq_maxr _ _).
 have LeftPadded:=padded_size width left_width left_word LeftBound LeftSize.
 have RightPadded:=padded_size width right_width right_word RightBound RightSize.
 split; first exact Typ. split.
 - rewrite Value ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity.
 - rewrite Value. destruct (is_zero(Store.acc cond store)); cbn [negb].
   + rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ RightPadded).
     exact(low_zext_any _ _ _).
   + rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ LeftPadded).
     exact(low_zext_any _ _ _).
Qed.
Print Assumptions mux_low.
Print Assumptions low_zext_any.
Print Assumptions mux_constant_reference_low.
End DecoderPriorityProjection.
