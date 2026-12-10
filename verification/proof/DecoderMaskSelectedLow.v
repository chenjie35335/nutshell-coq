From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require DecoderMaskSemantics DecoderMaskProjection ParameterizedRFTransitionCone.
Module DecoderMaskSelectedLow.
Theorem selected_mask_low choices phase path te store masked comparison source width n mask_width mask literal_width literal :
 n <= width -> mask_width <= width -> size mask=mask_width ->
 literal_width <= width -> size literal=literal_width -> TE.vtyp source te=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store masked
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint mask_width)mask)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store comparison
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint literal_width)literal)(@Eref VarOrder.T masked)) ->
 is_zero(Store.acc comparison store)=false ->
 andB (low n(Store.acc source store))(low n(zext(width-mask_width)mask))=low n(zext(width-literal_width)literal).
Proof.
 intros Bound MaskBound MaskSize LiteralBound LiteralSize SourceType MaskNode CompareNode Selected.
 have [MaskedType MaskedValue]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase path te store masked source width mask_width mask MaskBound MaskSize SourceType MaskNode.
 have MaskedSize:size(Store.acc masked store)=width.
 { rewrite MaskedValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase path te store comparison masked width literal_width literal LiteralBound LiteralSize MaskedSize MaskedType CompareNode.
 rewrite Compare in Selected.
 have Equal:(zext(width-literal_width)literal == Store.acc masked store)=true.
 { destruct (zext(width-literal_width)literal == Store.acc masked store) eqn:Test; first reflexivity.
   rewrite ?Test in Selected. discriminate Selected. }
 move/eqP:Equal=>Equal.
 have Low:=f_equal(low n)Equal.
 rewrite MaskedValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low (low_low _ Bound) DecoderMaskProjection.DecoderMaskProjection.low_andB in Low.
 symmetry. exact Low.
Qed.
Theorem guard_from_mask_low choices phase path te store masked comparison source width mask_width mask literal_width literal :
 mask_width <= width -> size mask=mask_width -> literal_width <= width -> size literal=literal_width ->
 TE.vtyp source te=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store masked
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T source)(@Econst VarOrder.T(Fuint mask_width)mask)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store comparison
 (@Eprim_binop VarOrder.T(Bcomp Beq)(@Econst VarOrder.T(Fuint literal_width)literal)(@Eref VarOrder.T masked)) ->
 andB (low width(Store.acc source store))(zext(width-mask_width)mask)=zext(width-literal_width)literal ->
 Store.acc comparison store=[::true].
Proof.
 intros MaskBound MaskSize LiteralBound LiteralSize SourceType MaskNode CompareNode Match.
 have [MaskedType MaskedValue]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node choices phase path te store masked source width mask_width mask MaskBound MaskSize SourceType MaskNode.
 have MaskedSize:size(Store.acc masked store)=width.
 { rewrite MaskedValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have PaddedSize:size(zext(width-mask_width)mask)=width.
 { by rewrite size_zext MaskSize (subnKC MaskBound). }
 have PaddedLow:low width(zext(width-mask_width)mask)=zext(width-mask_width)mask.
 { have Full:=low_size(zext(width-mask_width)mask). rewrite PaddedSize in Full. exact Full. }
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node choices phase path te store comparison masked width literal_width literal LiteralBound LiteralSize MaskedSize MaskedType CompareNode.
 by rewrite Compare MaskedValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low DecoderMaskProjection.DecoderMaskProjection.low_andB PaddedLow Match eqxx.
Qed.
Print Assumptions selected_mask_low.
Print Assumptions guard_from_mask_low.
End DecoderMaskSelectedLow.
