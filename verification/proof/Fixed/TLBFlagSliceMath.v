From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import MstatusBitProjection CSRDelegationReservedBitsMath.
From NutFixed Require Import TLBAccessedBits.
Module TLBFlagSliceMath.
Lemma bit0 word:nth false(extract 120 52 word)0=nth false word 52.
Proof.
 unfold extract,high. rewrite size_low.
 change(nth false(drop 52(low 121 word))0=nth false word 52).
 rewrite nth_drop. exact(MstatusBitProjection.MstatusBitProjection.nth_low_inside 121 word 52 Logic.eq_refl).
Qed.
Lemma bit6 word:nth false(extract 120 52 word)6=nth false word 58.
Proof.
 unfold extract,high. rewrite size_low.
 change(nth false(drop 52(low 121 word))6=nth false word 58).
 rewrite nth_drop. exact(MstatusBitProjection.MstatusBitProjection.nth_low_inside 121 word 58 Logic.eq_refl).
Qed.
Lemma lowflag0 word:nth false(extract 7 0 word)0=nth false word 0.
Proof.
 rewrite -(@low_as_extract 8 word Logic.eq_refl).
 exact(MstatusBitProjection.MstatusBitProjection.nth_low_inside 8 word 0 Logic.eq_refl).
Qed.
Lemma lowflag6 word:nth false(extract 7 0 word)6=nth false word 6.
Proof.
 rewrite -(@low_as_extract 8 word Logic.eq_refl).
 exact(MstatusBitProjection.MstatusBitProjection.nth_low_inside 8 word 6 Logic.eq_refl).
Qed.
Lemma flag_good word:TLBAccessedBits.TLBAccessedBits.entry_good word ->
 TLBAccessedBits.TLBAccessedBits.flag_good(LoCircuit.LoCircuit.fit(Fuint 8)
 (extract 7 0(LoCircuit.LoCircuit.fit(Fuint 69)(extract 120 52 word)))).
Proof.
 move=> Good. unfold TLBAccessedBits.TLBAccessedBits.flag_good.
 rewrite(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 8 _ 0 Logic.eq_refl)
 (MstatusBitProjection.MstatusBitProjection.nth_fit_inside 8 _ 6 Logic.eq_refl)lowflag0 lowflag6.
 rewrite(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 69 _ 0 Logic.eq_refl)
 (MstatusBitProjection.MstatusBitProjection.nth_fit_inside 69 _ 6 Logic.eq_refl)bit0 bit6.
 exact Good.
Qed.
Print Assumptions flag_good.
End TLBFlagSliceMath.
