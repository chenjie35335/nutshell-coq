From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths
 LoCircuit LoFormalExpr LoFormalCircuit LoFormalExecutionFacts LoFormalNodeEquations.
From NutProof Require MstatusBitProjection.
Module RFJointScoreBits.
Import MstatusBitProjection.MstatusBitProjection.
Lemma nth_and (left right : bits) index :
 nth false (andB left right) index = (nth false left index && nth false right index).
Proof.
 rewrite /andB /lift0.
 elim: index left right => [|index IH] [|a aa] [|b bb];
 rewrite ?lift_nil_cons ?lift_cons_nil ?lift_cons ?lift_nil /=; try reflexivity;
 try exact (IH _ _).
 all: rewrite IH; by rewrite ?nth_nil ?andFb ?andbF.
Qed.
Lemma nth_or (left right : bits) index :
 nth false (orB left right) index = (nth false left index || nth false right index).
Proof.
 rewrite /orB /lift0.
 elim: index left right => [|index IH] [|a aa] [|b bb];
 rewrite ?lift_nil_cons ?lift_cons_nil ?lift_cons ?lift_nil /=; try reflexivity;
 try exact (IH _ _).
 all: rewrite IH; by rewrite ?nth_nil ?orFb ?orbF.
Qed.
Lemma nth_inverse b n : n<size b ->
 nth false (invB b) n= ~~nth false b n.
Proof. move=> Lt. by rewrite /invB (nth_map false). Qed.
Lemma projected b n : 0<n -> n<32 ->
 nth false (false::extract 31 1 b) n=nth false b n.
Proof.
 destruct n=>// _ Lt. rewrite /extract /high size_low.
 change (nth false (drop 1 (low 32 b)) n=nth false b n.+1).
 rewrite nth_drop. exact (nth_low_inside 32 b _ Lt).
Qed.
Definition update b mask replace:=false::extract 31 1 (orB (andB b (invB mask)) replace).
Lemma bit b mask replace n : 0<n -> n<32 -> size mask=32 ->
 nth false (update b mask replace) n=
 ((nth false b n && ~~ nth false mask n) || nth false replace n).
Proof.
 move=> N LT W. by rewrite /update projected // nth_or nth_and nth_inverse // W.
Qed.
Lemma shifted b n : size b=32 -> n<32 ->
 nth false (shrB n b) 0=nth false b n.
Proof.
 move=> W N.
 have B:n<=32:=ltnW N.
 rewrite shrB_cat;last by rewrite W.
 have Z:32-n-32=0 by apply/eqP;rewrite subn_eq0 leq_subr.
 rewrite /high W (subKn B) Z.
 change (nth false (drop n b ++ zeros n) 0=nth false b n).
 rewrite nth_cat size_drop W subn_gt0.
 by rewrite N nth_drop addn0.
Qed.
Print Assumptions bit.
Print Assumptions shifted.
End RFJointScoreBits.
