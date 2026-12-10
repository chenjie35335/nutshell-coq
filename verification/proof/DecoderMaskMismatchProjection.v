From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import DecoderMaskSemantics DecoderMaskProjection.
Module DecoderMaskMismatchProjection.
Theorem actual_masked_mismatch_low choices phase path te store masked comparison source width n
 mask_width mask literal_width literal known :
 n<=width -> mask_width<=width -> size mask=mask_width ->
 literal_width<=width -> size literal=literal_width -> TE.vtyp source te=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store masked
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint mask_width)mask)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store comparison
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint literal_width)literal)(@Eref VarOrder.T masked)) ->
 low n(Store.acc source store)=known ->
 low n(zext(width-literal_width)literal) != andB known(low n(zext(width-mask_width)mask)) ->
 Store.acc comparison store=[::false].
Proof.
 intros Bound MaskBound MaskSize LiteralBound LiteralSize SourceType MaskNode CompareNode Known Different.
 have [MaskedType MaskedValue]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node
 choices phase path te store masked source width mask_width mask MaskBound MaskSize SourceType MaskNode.
 have MaskedSize:size(Store.acc masked store)=width.
 { rewrite MaskedValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node
 choices phase path te store comparison masked width literal_width literal
 LiteralBound LiteralSize MaskedSize MaskedType CompareNode.
 rewrite MaskedValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low in Compare.
 rewrite Compare.
 case Match:(zext(width-literal_width)literal == low width(andB(Store.acc source store)(zext(width-mask_width)mask)));
 last reflexivity.
 move/eqP:Match=>Match.
 have Low:=f_equal(low n)Match.
 rewrite (low_low _ Bound) DecoderMaskProjection.DecoderMaskProjection.low_andB Known in Low.
 by rewrite Low eqxx in Different.
Qed.
Print Assumptions actual_masked_mismatch_low.
End DecoderMaskMismatchProjection.
