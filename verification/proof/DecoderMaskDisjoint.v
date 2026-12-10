From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require Import DecoderMaskProjection.
Module DecoderMaskDisjoint.
Lemma andB_cross n a b c : size a=n -> size b=n -> size c=n ->
 andB (andB a b) c=andB (andB a c) b.
Proof.
 elim:n a b c=>[a b c|n IH a b c].
 - destruct a,b,c; intros A B C; try discriminate; reflexivity.
 - destruct a as [|x a],b as [|y b],c as [|z c]; intros A B C; try discriminate.
   have A':size a=n by injection A.
   have B':size b=n by injection B.
   have C':size c=n by injection C.
   rewrite !andB_cons (IH _ _ _ A' B' C').
   by rewrite -!andbA (andbC y z).
Qed.
Lemma matching_cross n word mask1 mask2 value1 value2 :
 size mask1=n -> size mask2=n ->
 value1=low n (andB word mask1) -> value2=low n (andB word mask2) ->
 andB value1 mask2=andB value2 mask1.
Proof.
 intros Width1 Width2 Match1 Match2.
 rewrite Match1 Match2 !DecoderMaskProjection.DecoderMaskProjection.low_andB.
 have Low1:low n mask1=mask1 by rewrite -{1}Width1 low_size.
 have Low2:low n mask2=mask2 by rewrite -{1}Width2 low_size.
 rewrite Low1 Low2. apply (andB_cross n); [apply size_low|exact Width1|exact Width2].
Qed.
Theorem disjoint_matches n word mask1 mask2 value1 value2 :
 size mask1=n -> size mask2=n ->
 andB value1 mask2 != andB value2 mask1 ->
 value1 == low n (andB word mask1) ->
 ~~(value2 == low n (andB word mask2)).
Proof.
 move=> Width1 Width2 Different /eqP Match1. apply/negP. move=> /eqP Match2.
 have Equal:=matching_cross n word mask1 mask2 value1 value2 Width1 Width2 Match1 Match2.
 by rewrite Equal eqxx in Different.
Qed.
Print Assumptions disjoint_matches.
End DecoderMaskDisjoint.
