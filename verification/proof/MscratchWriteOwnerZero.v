From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
Module MscratchWriteOwnerZero.
Lemma zero_take n word : is_zero word=true -> is_zero (take n word)=true.
Proof.
 move=> Zero. rewrite (is_zero_zeros Zero) take_zeros. exact (zeros_is_zero _).
Qed.
Lemma zero_zext n word : is_zero word=true -> is_zero (zext n word)=true.
Proof. move=> Zero. by rewrite /zext is_zero_cat Zero zeros_is_zero. Qed.
Lemma zero_sext n word : is_zero word=true -> is_zero (sext n word)=true.
Proof.
 move=> Zero. rewrite /sext (is_zero_zeros Zero) msb_zeros.
 change (is_zero (zeros (size word) ++ zeros n)=true).
 by rewrite is_zero_cat !zeros_is_zero.
Qed.
Lemma zero_fit typ word : is_zero word=true -> is_zero (LoCircuit.LoCircuit.fit typ word)=true.
Proof.
 move=> Zero. unfold LoCircuit.LoCircuit.fit. destruct typ;
 apply zero_take; first [exact (zero_zext _ _ Zero)|exact (zero_sext _ _ Zero)].
Qed.
Lemma zero_and_nil word : is_zero (andB [::] word)=true.
Proof.
 induction word as [|b word IH]; first reflexivity.
 rewrite /andB /lift0 lift_nil_cons.
 change (is_zero (andB [::] word)=true). exact IH.
Qed.
Lemma zero_and_left left right : is_zero left=true -> is_zero (andB left right)=true.
Proof.
 revert right. induction left as [|a left IH]; move=> right Zero; first exact (zero_and_nil right).
 rewrite is_zero_cons in Zero. move/andP:Zero=>[/eqP Head Tail]. subst a.
 destruct right as [|b right].
 - rewrite /andB /lift0 lift_cons_nil.
   change (is_zero (andB left [::])=true). exact (IH [::] Tail).
 - rewrite /andB /lift0 lift_cons.
   change (is_zero (andB left right)=true). exact (IH right Tail).
Qed.
Lemma zero_and_right left right : is_zero right=true -> is_zero (andB left right)=true.
Proof.
 revert left. induction right as [|a right IH]; move=> left Zero.
 - induction left as [|b left IH]; first reflexivity.
   rewrite /andB /lift0 lift_cons_nil. rewrite andbF.
   change (is_zero (andB left [::])=true). exact IH.
 - rewrite is_zero_cons in Zero. move/andP:Zero=>[/eqP Head Tail]. subst a.
   destruct left as [|b left].
   + exact (zero_and_nil _).
   + rewrite /andB /lift0 lift_cons andbF.
     change (is_zero (andB left right)=true). exact (IH left Tail).
Qed.
Lemma zero_band_left t1 t2 left right : is_zero left=true ->
 is_zero (LoFirrtl.ebinop_op Band t1 t2 left right)=true.
Proof.
 move=> Zero. destruct t1,t2; cbn [LoFirrtl.ebinop_op]; try exact Zero;
 apply zero_and_left; first [exact (zero_zext _ _ Zero)|exact (zero_sext _ _ Zero)].
Qed.
Lemma zero_band_uint_right w1 w2 left right : is_zero right=true ->
 is_zero (LoFirrtl.ebinop_op Band (Fuint w1) (Fuint w2) left right)=true.
Proof. move=> Zero. apply zero_and_right. exact (zero_zext _ _ Zero). Qed.
Print Assumptions zero_band_left.
End MscratchWriteOwnerZero.
