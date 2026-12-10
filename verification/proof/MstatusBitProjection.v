From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
Module MstatusBitProjection.
Lemma nth_low_inside n word i : i < n -> nth false (low n word) i = nth false word i.
Proof.
 elim: n word i => [|n IH] word i Bound; first discriminate Bound.
 case: word => [|b word]; case: i Bound => [|i] Bound; try reflexivity.
 - rewrite /low subn0 /=.
   change (nth false (copy n false) i = false).
   have IH0:=IH [::] i Bound.
   rewrite /low subn0 /= in IH0.
   rewrite nth_nil in IH0. exact IH0.
 - change (nth false (low n word) i = nth false word i).
   exact (IH word i Bound).
Qed.
Lemma fit_uint_low width word : LoCircuit.LoCircuit.fit (Fuint width) word = low width word.
Proof.
 case/orP: (leq_total width (size word)) => Bounds.
 - have Sub : (width - size word = 0)%nat by apply/eqP; rewrite subn_eq0.
   by rewrite /LoCircuit.LoCircuit.fit /= Sub zext0 /low Sub zeros0 cats0.
 - rewrite (low_oversize Bounds) /LoCircuit.LoCircuit.fit /=.
   rewrite take_oversize; [reflexivity|].
   by rewrite size_zext (subnKC Bounds).
Qed.
Lemma nth_fit_inside width word i : i < width ->
 nth false (LoCircuit.LoCircuit.fit (Fuint width) word) i = nth false word i.
Proof. move=>Bound. rewrite fit_uint_low. exact (nth_low_inside _ _ _ Bound). Qed.
Print Assumptions nth_fit_inside.
End MstatusBitProjection.
