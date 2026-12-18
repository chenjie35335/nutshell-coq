From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.

Module SignedDivisionOverflowFacts.
(* The corrected Chisel literal uses BigInt, so RV64 has bit 63 set.
   This module describes bitvectors only; circuit embedding is separate. *)
Definition minimum width : bits := zeros width.-1 ++ [::true].
Definition quotient width left right :=
 if low width right == zeros width then ones width
 else low width (sdivB (low width left) (low width right)).
Definition reference_quotient width left right :=
 if low width right == zeros width then ones width
 else if (low width left == minimum width) && (low width right == ones width)
 then minimum width
 else low width (sdivB (low width left) (low width right)).

Lemma overflow64 : low 64 (sdivB (minimum 64) (ones 64)) = minimum 64.
Proof. vm_compute. reflexivity. Qed.
Lemma overflow32 : low 32 (sdivB (minimum 32) (ones 32)) = minimum 32.
Proof. vm_compute. reflexivity. Qed.

Lemma reference_quotient_correct width :
 low width (sdivB (minimum width) (ones width)) = minimum width ->
 forall left right, reference_quotient width left right = quotient width left right.
Proof.
 move=> Overflow left right. rewrite /reference_quotient /quotient.
 case Zero: (low width right == zeros width); first reflexivity.
 case Pair: ((low width left == minimum width) && (low width right == ones width)); last reflexivity.
 move/andP: Pair=> [/eqP Left /eqP Right].
 by rewrite Left Right Overflow.
Qed.
Theorem reference_quotient64 left right :
 reference_quotient 64 left right = quotient 64 left right.
Proof. exact (reference_quotient_correct 64 overflow64 left right). Qed.
Theorem reference_quotient32 left right :
 reference_quotient 32 left right = quotient 32 left right.
Proof. exact (reference_quotient_correct 32 overflow32 left right). Qed.
Print Assumptions reference_quotient64.
Print Assumptions reference_quotient32.
End SignedDivisionOverflowFacts.
