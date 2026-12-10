From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module DecoderMaskProjection.
Lemma andB_nil_left bs : andB [::] bs=zeros(size bs).
Proof.
 elim:bs=>[|b bs IH]; first reflexivity.
 rewrite /andB /lift0 lift_nil_cons.
 change (false::andB [::] bs=false::zeros(size bs)).
 by rewrite IH.
Qed.
Lemma andB_nil_right bs : andB bs [::]=zeros(size bs).
Proof.
 elim:bs=>[|b bs IH]; first reflexivity.
 rewrite /andB /lift0 lift_cons_nil andbF.
 change (false::andB bs [::]=false::zeros(size bs)).
 by rewrite IH.
Qed.
Lemma low_andB n a b : low n (andB a b)=andB (low n a) (low n b).
Proof.
 elim:n a b=>[a b|n IH a b].
 - rewrite !low0. reflexivity.
 - case:a=>[|x xs].
   + rewrite andB_nil_left low_zeros low_nil.
     have Zero:=and0B (low n.+1 b). rewrite size_low in Zero. symmetry. exact Zero.
   + case:b=>[|y ys].
     * rewrite andB_nil_right low_zeros low_nil.
       have Zero:=andB0 (low n.+1 (x::xs)). rewrite size_low in Zero. symmetry. exact Zero.
     * by rewrite andB_cons !low_cons andB_cons IH.
Qed.
Lemma low_mask_ones n word mask : low n mask=ones n -> low n (andB word mask)=low n word.
Proof.
 intro Mask. rewrite low_andB Mask.
 have Keep:=andB1 (low n word). rewrite size_low in Keep. exact Keep.
Qed.
Theorem masked_match_low n word mask literal :
 low n mask=ones n -> andB word mask=literal -> low n word=low n literal.
Proof. intros Mask Match. rewrite -Match (low_mask_ones n word mask Mask). reflexivity. Qed.
Theorem fitted_masked_match_low n width word mask literal :
 n <= width -> low n mask=ones n -> low width (andB word mask)=literal ->
 low n word=low n literal.
Proof.
 intros Bound Mask Match. rewrite -Match (low_low _ Bound) (low_mask_ones n word mask Mask). reflexivity.
Qed.
Print Assumptions low_andB.
Print Assumptions masked_match_low.
Print Assumptions fitted_masked_match_low.
End DecoderMaskProjection.
