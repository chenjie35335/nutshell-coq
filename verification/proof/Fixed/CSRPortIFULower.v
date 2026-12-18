From Coq Require Import ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Firrtl_with_implicit_widths.
From NutFixed Require Import CSRPortIFUIncrement CSRPortIFUOffsets.
From NutFixed Require Import CSRPortIFUNextRegion.
Module CSRPortIFULower.
Import CSRPortIFUNextRegion.CSRPortIFUNextRegion.
Definition half p:=exists a b,extract 2 0 p=[::a;b;false].
Definition four:=[::false;false;true].
Definition two:=[::false;true;false].
Definition six:=[::false;true;true].
Lemma even p:lsb (next p)=lsb p.
Proof.
 have T x:lsb (low 3 x)=lsb x by destruct x.
 rewrite -(T (next p)) shift. rewrite -(T p). have W:size (low 3 p)= 3 by rewrite size_low.
 unfold delta. case:(is_zero (extract 1 1 p));move:(low 3 p) W=>[|a [|b [|c [|d tl]]]] W;try discriminate W;by destruct a,b,c.
Qed.
Lemma force p:lsb p=false ->half p ->extract 2 0 (next p)=four.
Proof.
 move=> E [a [b H]]. rewrite -(@low_as_extract 3 _ Logic.eq_refl) shift.
 destruct p as [|d [|e [|f l]]];first reflexivity.
 - by destruct d.
 - by destruct d,e.
 have Tiny:low 3 ([::d;e;f]++l)=[::d;e;f] by rewrite (@low_size_cat _ _ _ (Logic.eq_refl : size [::d;e;f]= 3)).
 rewrite -(@low_as_extract 3 _ Logic.eq_refl) Tiny in H.
 rewrite Tiny. destruct d,e,f;first [discriminate E|discriminate H|reflexivity].
Qed.
Lemma high p:extract 2 0 p=four ->~half p.
Proof. move=> E [a [b H]]. by rewrite E in H. Qed.
Lemma head p:extract 2 0 p=two \/extract 2 0 p=four \/extract 2 0 p=[::false;false;false] ->lsb p=false.
Proof.
 have T x:lsb (low 3 x)=lsb x by destruct x.
 rewrite -(T p) (@low_as_extract 3 _ Logic.eq_refl).
 by move=>[->|[->|->]].
Qed.
End CSRPortIFULower.
