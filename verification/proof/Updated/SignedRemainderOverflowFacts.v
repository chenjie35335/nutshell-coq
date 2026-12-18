From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutUpdated Require Import SignedDivisionOverflowFacts.

Module SignedRemainderOverflowFacts.
Import SignedDivisionOverflowFacts.SignedDivisionOverflowFacts.
Definition remainder width left right :=
 if low width right == zeros width then low width left
 else low width (sremB (low width left) (low width right)).
Definition reference_remainder width left right :=
 if low width right == zeros width then low width left
 else if (low width left == minimum width) && (low width right == ones width)
 then zeros width
 else low width (sremB (low width left) (low width right)).

Lemma overflow64 : low 64 (sremB (minimum 64) (ones 64)) = zeros 64.
Proof. vm_compute. reflexivity. Qed.
Lemma overflow32 : low 32 (sremB (minimum 32) (ones 32)) = zeros 32.
Proof. vm_compute. reflexivity. Qed.
Lemma reference_remainder_correct width :
 low width (sremB (minimum width) (ones width)) = zeros width ->
 forall left right, reference_remainder width left right = remainder width left right.
Proof.
 move=> Overflow left right. rewrite /reference_remainder /remainder.
 case Zero: (low width right == zeros width); first reflexivity.
 case Pair: ((low width left == minimum width) && (low width right == ones width)); last reflexivity.
 move/andP: Pair=> [/eqP Left /eqP Right].
 by rewrite Left Right Overflow.
Qed.
Theorem reference_remainder64 left right :
 reference_remainder 64 left right = remainder 64 left right.
Proof. exact (reference_remainder_correct 64 overflow64 left right). Qed.
Theorem reference_remainder32 left right :
 reference_remainder 32 left right = remainder 32 left right.
Proof. exact (reference_remainder_correct 32 overflow32 left right). Qed.
Print Assumptions reference_remainder64.
Print Assumptions reference_remainder32.
End SignedRemainderOverflowFacts.
