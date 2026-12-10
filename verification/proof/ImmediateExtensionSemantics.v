From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
Module ImmediateExtensionSemantics.
(* The same checked sign-bit/mux/concat normalization used by
   PCSignExtensionArithmetic, parameterized by the immediate payload width. *)
Definition sign_bit width word := LoCircuit.LoCircuit.fit (Fuint 1)
 (extract 0 0 (LoCircuit.LoCircuit.fit (Fuint 1) (extract (width-1) (width-1) word))).
Definition sign_extend width word := LoCircuit.LoCircuit.fit (Fuint 64)
 (cat word (LoCircuit.LoCircuit.fit (Fuint (64-width))
 (if ~~is_zero (sign_bit width word) then nseq (64-width) true else nseq (64-width) false))).
Lemma sign_bit_msb width word : size word = width -> sign_bit width word = [::msb word].
Proof.
 intro Width. have Top:=extract_msb word. rewrite Width in Top.
 unfold sign_bit. rewrite Top. destruct (msb word); reflexivity.
Qed.
Theorem sign_extend_is_sext width word : width <= 64 -> size word = width ->
 sign_extend width word = sext (64-width) word.
Proof.
 intros Bound Width.
 unfold sign_extend. rewrite (sign_bit_msb width word Width) is_zero_singleton negbK.
 have Padding : (if msb word then nseq (64-width) true else nseq (64-width) false) = nseq (64-width) (msb word).
 { destruct (msb word); reflexivity. }
 rewrite Padding (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ (size_nseq _ _)).
 have ExtendedWidth : size (cat word (nseq (64-width) (msb word))) = 64.
 { rewrite size_cat Width size_nseq (subnKC Bound). reflexivity. }
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width _ _ ExtendedWidth). reflexivity.
Qed.
Theorem fit_is_zero_extend width word : width <= 64 -> size word = width ->
 LoCircuit.LoCircuit.fit (Fuint 64) word = zext (64-width) word.
Proof.
 intros Bound Width.
 have Expanded : size (zext (64-width) word) = 64 by rewrite size_zext Width (subnKC Bound).
 cbn [LoCircuit.LoCircuit.fit sizeof_fgtyp]. rewrite Width.
 rewrite <-Expanded at 1. exact (take_size _).
Qed.
Lemma primitive_extension_is_sext width word : size word = width ->
 cat word (if ~~is_zero (extract 0 0 (extract (width-1) (width-1) word))
 then nseq (64-width) true else nseq (64-width) false) = sext (64-width) word.
Proof.
 intro Width. have Top:=extract_msb word. rewrite Width in Top.
 rewrite Top /sext. destruct (msb word); reflexivity.
Qed.
Print Assumptions primitive_extension_is_sext.
Print Assumptions sign_extend_is_sext.
Print Assumptions fit_is_zero_extend.
End ImmediateExtensionSemantics.
