From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutFixed Require Import TLBPageAddressShape TLBAddressSourceCore.
Module TLBAddressCanonicalFields.
Local Notation address := TLBPageAddressShape.TLBPageAddressShape.address.
Definition page (word:bits) := low 44 (drop 12 word).
Definition index (word:bits) := low 9 (drop 3 word).
Lemma page_address p i : size p = 44 -> size i = 9 -> page (address p i) = p.
Proof.
 move=> P I.
 have Prefix:size (zeros 3 ++ i) = 12 by rewrite size_cat size_zeros I.
 have Form:address p i = (zeros 3 ++ i) ++ (p ++ zeros 8).
 { by rewrite /address !catA. }
 rewrite /page Form (@drop_size_cat bool 12 _ _ Prefix).
 exact (@low_size_cat 44 p (zeros 8) P).
Qed.
Lemma index_address p i : size p = 44 -> size i = 9 -> index (address p i) = i.
Proof.
 move=> P I.
 have Form:address p i = zeros 3 ++ (i ++ (p ++ zeros 8)).
 { by rewrite /address !catA. }
 rewrite /index Form (@drop_size_cat bool 3 _ _ (size_zeros 3)).
 exact (@low_size_cat 9 i (p ++ zeros 8) I).
Qed.
Theorem canonical word : TLBAddressSourceCore.TLBAddressSourceCore.shape word ->
 size (page word) = 44 /\ size (index word) = 9 /\ word = address (page word) (index word).
Proof.
 move=> [p [i [P [I ->]]]].
 rewrite (page_address p i P I) (index_address p i P I).
 exact (conj P (conj I Logic.eq_refl)).
Qed.
Theorem physical32 word : TLBAddressSourceCore.TLBAddressSourceCore.shape word ->
 (high 32 word = zeros 32 <-> high 24 (page word) = zeros 24).
Proof.
 move=> Shape. have [P [I Form]]:= canonical word Shape.
 have Bound:= TLBPageAddressShape.TLBPageAddressShape.physical32_iff (page word) (index word) P I.
 rewrite -Form in Bound. exact Bound.
Qed.
Theorem upper_necessary actual reference :
 TLBAddressSourceCore.TLBAddressSourceCore.shape reference ->
 high 32 actual = zeros 32 -> actual = reference -> high 24 (page reference) = zeros 24.
Proof.
 move=> Shape Upper Equal. apply (proj1 (physical32 reference Shape)).
 by rewrite -Equal.
Qed.
End TLBAddressCanonicalFields.
Print Assumptions TLBAddressCanonicalFields.canonical.
Print Assumptions TLBAddressCanonicalFields.upper_necessary.
