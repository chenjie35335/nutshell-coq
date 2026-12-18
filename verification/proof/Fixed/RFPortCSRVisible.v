From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require MstatusBitProjection.
Module CSRVisible.
Import MstatusBitProjection.MstatusBitProjection.
Record source := Src { span:nat; old:bits; mask:bits }.
Definition bit a i := nth false a i.
Definition shown a i := (i < span a) && bit (mask a) i.
Definition exposes a := low 64 (low (span a) (andB (old a) (mask a))).
Definition empty := Src 0 [::] [::].
(* Agreement is required on jointly readable source bits. A one-sided
   mask requires a zero only on that side. Hidden bits are unrestricted. *)
Definition coherent a b :=
 forall i, i<64 ->
 (shown a i -> shown b i -> bit (old a) i=bit (old b) i) /\
 (shown a i -> shown b i=false -> bit (old a) i=false) /\
 (shown a i=false -> shown b i -> bit (old b) i=false).
Lemma bit_and a b i : bit (andB a b) i = bit a i && bit b i.
Proof.
 case: (ltnP i (maxn (size a) (size b)))=> B.
 - rewrite /bit /andB /lift0 /lift.
   rewrite (nth_map (false,false)); last by rewrite size_extzip.
   by rewrite nth_extzip.
 - have L:=leq_trans (leq_maxl _ _) B. have R:=leq_trans (leq_maxr _ _) B.
   rewrite /bit (nth_default _ L) (nth_default _ R).
   by rewrite nth_default // size_andB.
Qed.
Lemma swap a b : andB a b=andB b a.
Proof.
 apply (@eq_from_nth _ false); first by rewrite !size_andB maxnC.
 move=> i _. change (bit (andB a b) i=bit (andB b a) i). by rewrite !bit_and andbC.
Qed.
Lemma exposed a i : i<64 -> bit (exposes a) i = bit (old a) i && shown a i.
Proof.
 move=> Bound. rewrite /exposes /shown /bit (nth_low_inside _ _ _ Bound).
 case: (ltnP i (span a))=> B.
 - rewrite (nth_low_inside _ _ _ B) andTb. exact (bit_and _ _ _).
 - by rewrite nth_default ?size_low // andFb andbF.
Qed.
Theorem aligned a b : coherent a b -> exposes a=exposes b.
Proof.
 move=> H. apply (@eq_from_nth _ false); first by rewrite /exposes !size_low.
 move=> i. rewrite /exposes size_low. move=> Bound.
 change (bit (exposes a) i=bit (exposes b) i).
 rewrite !exposed //.
 have [Both [OnlyA OnlyB]]:=H i Bound.
 case A:(shown a i);case B:(shown b i).
 - by rewrite (Both A B).
 - by rewrite (OnlyA A B) andbF.
 - by rewrite (OnlyB A B) andbF.
 - by rewrite !andbF.
Qed.
Print Assumptions aligned.
End CSRVisible.
