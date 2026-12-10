From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalNodeEquations.
From NutProof Require Import DecoderMaskSemantics DecoderMaskProjection.
Module DecoderMaskMatchProjection.
Theorem actual_masked_match_low choices phase path te store masked comparison source width n
 mask_width mask literal_width literal :
 n <= width -> mask_width <= width -> size mask=mask_width ->
 literal_width <= width -> size literal=literal_width -> TE.vtyp source te=Fuint width ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store masked
 (@Eprim_binop VarOrder.T Band (@Eref VarOrder.T source) (@Econst VarOrder.T (Fuint mask_width) mask)) ->
 LoFormalNodeEquations.LoFormalNodeEquations.final_node_equation choices phase path te store comparison
 (@Eprim_binop VarOrder.T (Bcomp Beq) (@Econst VarOrder.T (Fuint literal_width) literal) (@Eref VarOrder.T masked)) ->
 low n (zext (width-mask_width) mask)=ones n -> Store.acc comparison store=[::true] ->
 low n (Store.acc source store)=low n (zext(width-literal_width) literal).
Proof.
 intros LowBound MaskBound MaskSize LiteralBound LiteralSize SourceType MaskNode CompareNode LowMask Selected.
 have [MaskedType MaskedValue]:=DecoderMaskSemantics.DecoderMaskSemantics.band_literal_node
 choices phase path te store masked source width mask_width mask MaskBound MaskSize SourceType MaskNode.
 have MaskedSize : size(Store.acc masked store)=width.
 { rewrite MaskedValue ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 have Compare:=DecoderMaskSemantics.DecoderMaskSemantics.equal_literal_node
 choices phase path te store comparison masked width literal_width literal
 LiteralBound LiteralSize MaskedSize MaskedType CompareNode.
 rewrite Compare in Selected.
 have Equal : (zext(width-literal_width)literal == Store.acc masked store)=true.
 { inversion Selected. reflexivity. }
 move/eqP:Equal=>Equal.
 have Match : low width(andB(Store.acc source store)(zext(width-mask_width)mask))=
 zext(width-literal_width)literal.
 { rewrite -ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low -MaskedValue. symmetry. exact Equal. }
 exact (DecoderMaskProjection.DecoderMaskProjection.fitted_masked_match_low
 n width (Store.acc source store) (zext(width-mask_width)mask)
 (zext(width-literal_width)literal) LowBound LowMask Match).
Qed.
Print Assumptions actual_masked_match_low.
End DecoderMaskMatchProjection.
