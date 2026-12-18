From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module TLBPageAddressShape.
(* The unchanged 64-bit reference PTE address: (PPN << 12)+(VPNslice << 3).
   Bits are least-significant first. No circuit or trace is imported. *)
Definition address (p i:bits) := zeros 3 ++ ((i ++ p) ++ zeros 8).
Lemma size_address p i : size p = 44 -> size i = 9 -> size (address p i) = 64.
Proof. move=> P I. by rewrite /address !size_cat P I. Qed.
Lemma upper_address p i : size p = 44 -> size i = 9 ->
 high 32 (address p i) = high 24 p ++ zeros 8.
Proof.
 move=> P I.
 have Split : low 20 p ++ high 24 p = p.
 { apply cat_low_high. by rewrite P. }
 have Shape : address p i = (zeros 3 ++ i ++ low 20 p) ++ (high 24 p ++ zeros 8).
 { by rewrite /address -{1}Split !catA. }
 rewrite Shape. apply high_size_cat. by rewrite size_cat size_high size_zeros.
Qed.
Lemma physical32_iff p i : size p = 44 -> size i = 9 ->
 (high 32 (address p i) = zeros 32 <-> high 24 p = zeros 24).
Proof.
 move=> P I. rewrite (upper_address p i P I). split.
 - move=> Zero. have Low := f_equal (low 24) Zero.
   rewrite (@low_size_cat 24 _ _ (@size_high 24 p)) low_zeros in Low. exact Low.
 - move=> Zero. by rewrite Zero zeros_cats.
Qed.
End TLBPageAddressShape.
Print Assumptions TLBPageAddressShape.physical32_iff.
