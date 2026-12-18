From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutFixed Require Import CSRPortIFUIncrement CSRPortIFUOffsets.
From NutFixed Require Import CSRPortIFUNextRegion.
Module CSRPortIFURegionBound.
Import CSRPortIFUOffsets.CSRPortIFUOffsets CSRPortIFUNextRegion.CSRPortIFUNextRegion.
Lemma modular p:next (low 39 p)=next p.
Proof.
 have H:extract 1 1 (low 39 p)=extract 1 1 p.
 { change (high 1 (low 2 (low 39 p))=high 1 (low 2 p)).
   by rewrite (low_low _ (Logic.eq_refl true:2<=39)). }
 rewrite /next /delta H.
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!(to_Zpos_mod_pow2 _ 39) !LoFirrtl.to_Zpos_addB_ext -(to_Zpos_mod_pow2 _ 39).
 by rewrite Z.add_mod_idemp_l;last discriminate.
Qed.
Theorem forced p:extract 2 0 (next p)=[::false;false;true] ->
 region (next p)=region (low 39 p).
Proof.
 rewrite -(modular p).
 exact (CSRPortIFUNextRegion.CSRPortIFUNextRegion.forced _ (size_low _ _)).
Qed.
Print Assumptions forced.
End CSRPortIFURegionBound.
