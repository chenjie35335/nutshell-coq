From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import MstatusBitProjection CSRDelegationReservedBitsMath.
From NutFixed Require Import TLBAccessedBits.
From NutFixed Require Import TLBFlagSliceMath.
Module TLBFlagLogic.
Lemma fit_good width word:6 < width -> TLBAccessedBits.TLBAccessedBits.flag_good word ->
 TLBAccessedBits.TLBAccessedBits.flag_good(LoCircuit.LoCircuit.fit(Fuint width)word).
Proof.
 move=> Bound Good. have Small:0 < width :=leq_ltn_trans(erefl true:0 <= 6)Bound.
 unfold TLBAccessedBits.TLBAccessedBits.flag_good in Good |- *.
 rewrite(MstatusBitProjection.MstatusBitProjection.nth_fit_inside width word 0 Small)
 (MstatusBitProjection.MstatusBitProjection.nth_fit_inside width word 6 Bound). exact Good.
Qed.
Lemma field_good word:TLBAccessedBits.TLBAccessedBits.entry_good word ->
 TLBAccessedBits.TLBAccessedBits.flag_good(LoCircuit.LoCircuit.fit(Fuint 69)(extract 120 52 word)).
Proof.
 move=> Good. apply(fit_good 69 _ Logic.eq_refl).
 unfold TLBAccessedBits.TLBAccessedBits.flag_good.
 rewrite TLBFlagSliceMath.TLBFlagSliceMath.bit0 TLBFlagSliceMath.TLBFlagSliceMath.bit6. exact Good.
Qed.
Lemma low_good word:TLBAccessedBits.TLBAccessedBits.flag_good word ->
 TLBAccessedBits.TLBAccessedBits.flag_good(LoCircuit.LoCircuit.fit(Fuint 8)(extract 7 0 word)).
Proof.
 move=> Good. apply(fit_good 8 _ Logic.eq_refl).
 unfold TLBAccessedBits.TLBAccessedBits.flag_good.
 rewrite TLBFlagSliceMath.TLBFlagSliceMath.lowflag0 TLBFlagSliceMath.TLBFlagSliceMath.lowflag6. exact Good.
Qed.
Print Assumptions field_good.
Print Assumptions low_good.
End TLBFlagLogic.
