From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import MstatusBitProjection CSRDelegationReservedBitsMath.
From NutFixed Require Import TLBAccessedBits.
Module TLBValidBitMath.
Definition valid_word word:=LoCircuit.LoCircuit.fit(Fuint 1)(LoCircuit.LoCircuit.fit(Fuint 1)
 (extract 0 0(LoCircuit.LoCircuit.fit(Fuint 8)(LoCircuit.LoCircuit.fit(Fuint 8)
 (LoCircuit.LoCircuit.fit(Fuint 8)(extract 59 52(LoCircuit.LoCircuit.fit(Fuint 121)word))))))).
Lemma one_live word:is_zero(LoCircuit.LoCircuit.fit(Fuint 1)word)=false ->nth false word 0=true.
Proof.
 destruct word as [|[] tail]; unfold LoCircuit.LoCircuit.fit,zext; simpl; rewrite ?take0; simpl; intros H; try discriminate; reflexivity.
Qed.
Lemma extracted0 word:nth false(extract 59 52 word)0=nth false word 52.
Proof.
 unfold extract,high. rewrite size_low.
 change(nth false(drop 52(low 60 word))0=nth false word 52).
 rewrite nth_drop. exact(MstatusBitProjection.MstatusBitProjection.nth_low_inside 60 word 52 Logic.eq_refl).
Qed.
Lemma valid word:is_zero(valid_word word)=false ->nth false word 52=true.
Proof.
 unfold valid_word. move=> Live. have Bit:=one_live _ Live.
 rewrite(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 1 _ 0 Logic.eq_refl)in Bit.
 rewrite -(@low_as_extract 1 _ Logic.eq_refl)in Bit.
 rewrite(MstatusBitProjection.MstatusBitProjection.nth_low_inside 1 _ 0 Logic.eq_refl)in Bit.
 do 3 rewrite(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 8 _ 0 Logic.eq_refl)in Bit.
 rewrite extracted0(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 121 _ 52 Logic.eq_refl)in Bit.
 exact Bit.
Qed.
Print Assumptions valid.
End TLBValidBitMath.
