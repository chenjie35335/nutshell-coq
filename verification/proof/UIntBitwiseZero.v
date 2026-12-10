From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module UIntBitwiseZero.
Lemma or_nil_left word : orB [::] word=word.
Proof.
 induction word as[|bit tail IH];first reflexivity.
 unfold orB,lift0 in *. rewrite lift_nil_cons. by rewrite IH.
Qed.
Lemma or_nil_right word : orB word [::]=word.
Proof.
 induction word as[|bit tail IH];first reflexivity.
 unfold orB,lift0 in *. rewrite lift_cons_nil. by rewrite orbF IH.
Qed.
Lemma or_zero_test left right : is_zero(orB left right)=is_zero left && is_zero right.
Proof.
 move:right. induction left as[|bit tail IH];intro right.
 - by rewrite or_nil_left.
 - destruct right as[|other rest].
   + by rewrite or_nil_right andbT.
   + rewrite orB_cons !is_zero_cons IH. destruct bit,other;by rewrite /= ?andbF ?andbT.
Qed.
Lemma or_nonzero_left left right : is_zero left=false -> is_zero(orB left right)=false.
Proof. intro Nonzero. by rewrite or_zero_test Nonzero. Qed.
Lemma or_nonzero_right left right : is_zero right=false -> is_zero(orB left right)=false.
Proof. intro Nonzero. by rewrite or_zero_test Nonzero andbF. Qed.
End UIntBitwiseZero.
Print Assumptions UIntBitwiseZero.or_zero_test.
