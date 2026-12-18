From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
Module MemoryDataQueueDataMath.
(* The DUT may replicate low data across the store bus. Only the
   selected bits can affect the masked XOR in assertion 81. *)
Theorem selected_bits n p (x y:bits) :
 size x = n+p -> size y = n+p -> low n x = low n y ->
 let m := ones n ++ zeros p in andB (xorB x (andB y m)) m = zeros (n+p).
Proof.
 elim: n x y => [|n IH] x y X Y E.
 - rewrite add0n in X,Y *. cbn zeta. change (andB (xorB x (andB y (zeros p))) (zeros p) = zeros p).
   have Z := andB0 (xorB x (andB y (zeros p))).
   rewrite size_xorB size_andB X Y size_zeros !maxnn in Z. exact Z.
 - rewrite addSn in X,Y *. destruct x as [|a x]; first discriminate.
   destruct y as [|b y]; first discriminate.
   have SX := Nat.succ_inj _ _ X. have SY := Nat.succ_inj _ _ Y.
   rewrite !low_cons in E. inversion E as [[Eq Tail]]. subst b.
   cbn zeta. rewrite -ones_cons cat_cons (andB_cons a y true _) xorB_cons andB_cons (IH x y SX SY Tail).
   by destruct a.
Qed.
Print Assumptions selected_bits.
End MemoryDataQueueDataMath.
