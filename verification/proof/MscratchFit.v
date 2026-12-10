From Coq Require Import List ZArith Arith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
Module MscratchFit.
Lemma fit_zext_to width a word : size word = a -> a <= width ->
 LoCircuit.LoCircuit.fit (Fuint width) (zext (width-a) word) = LoCircuit.LoCircuit.fit (Fuint width) word.
Proof.
 move=> Size Bound.
 have Extended : size (zext (width-a) word) = width by rewrite size_zext Size subnKC.
 have WordBound : size word <= width by rewrite Size.
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width width _ Extended).
 rewrite NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low.
 by rewrite (low_oversize WordBound) /zext Size.
Qed.
Print Assumptions fit_zext_to.
End MscratchFit.
