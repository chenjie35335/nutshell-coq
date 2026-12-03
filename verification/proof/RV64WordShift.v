From Coq Require Import Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From firrtl Require Import Semantics_with_implicit_widths.
From NutReference Require Import RFShiftArithmetic.

(* Reference-side bitvector mathematics only.  The imported barrel function
   is the unchanged 32-bit proof-library function, NOT the current NutCore AST.
   Lookup, expression, execution-history, decode, operand, and checker adapters
   for NutCore and its RV64 reference instance remain separate obligations.

   RV64I SLLW/SRLW/SRAW (and SLLIW/SRLIW/SRAIW) shift low32(rs1) by
   low5(rs2/imm), then sign-extend the 32-bit result to XLEN=64. *)
Definition rv64_word_barrel direction arithmetic (left right : bits) : bits :=
  sext_to 64 (rf_shift_word direction arithmetic (take 32 left) (take 32 right)).

Definition rv64_word_shift_spec direction arithmetic (left right : bits) : bits :=
  sext_to 64 (rf_shift_spec direction arithmetic (take 32 left)
    (to_nat (take 5 right))).

Lemma rv64_low_word_width (word : bits) :
  size word = 64%nat -> size (take 32 word) = 32%nat.
Proof. intros Width. rewrite size_take Width. reflexivity. Qed.

Lemma rv64_word_shift_amount_bounded right :
  size right = 64%nat -> (to_nat (take 5 right) < 32)%coq_nat.
Proof.
  intros Width. pose proof (to_nat_bounded (take 5 right)) as Bound.
  rewrite size_take Width in Bound. exact (elimT ltP Bound).
Qed.

Lemma rv64_word_barrel_correct direction arithmetic left right :
  size left = 64%nat -> size right = 64%nat ->
  rv64_word_barrel direction arithmetic left right =
    rv64_word_shift_spec direction arithmetic left right.
Proof.
  intros Left Right. unfold rv64_word_barrel, rv64_word_shift_spec.
  rewrite (rf_shift_word_correct direction arithmetic (take 32 left) (take 32 right)
    (rv64_low_word_width left Left) (rv64_low_word_width right Right)).
  rewrite take_takel; reflexivity.
Qed.

Lemma word_sign_extension_width n word :
  size word <= n -> size (sext_to n word) = n.
Proof. intros Width. unfold sext_to. rewrite size_sext. exact (subnKC Width). Qed.

Lemma word_zero_extension_width n word :
  size word <= n -> size (zext_to n word) = n.
Proof. intros Width. unfold zext_to. rewrite size_zext. exact (subnKC Width). Qed.

Lemma pure_word_shift_width direction arithmetic word amount :
  size word = 32%nat ->
  size (rf_shift_spec direction arithmetic word amount) = 32%nat.
Proof.
  intros Width. unfold rf_shift_spec. destruct direction, arithmetic.
  - apply word_sign_extension_width. rewrite size_drop Width. apply leq_subr.
  - apply word_zero_extension_width. rewrite size_drop Width. apply leq_subr.
  - rewrite size_take size_cat size_zeros Width. apply/minn_idPl. apply leq_addl.
  - rewrite size_take size_cat size_zeros Width. apply/minn_idPl. apply leq_addl.
Qed.

Lemma rv64_word_shift_spec_width direction arithmetic left right :
  size left = 64%nat ->
  size (rv64_word_shift_spec direction arithmetic left right) = 64%nat.
Proof.
  intros Left. unfold rv64_word_shift_spec. apply word_sign_extension_width.
  rewrite (pure_word_shift_width direction arithmetic (take 32 left)
    (to_nat (take 5 right)) (rv64_low_word_width left Left)). reflexivity.
Qed.

Lemma rv64_word_barrel_width direction arithmetic left right :
  size left = 64%nat -> size right = 64%nat ->
  size (rv64_word_barrel direction arithmetic left right) = 64%nat.
Proof.
  intros Left Right. rewrite (rv64_word_barrel_correct direction arithmetic left right Left Right).
  exact (rv64_word_shift_spec_width direction arithmetic left right Left).
Qed.

Corollary rv64_sllw_reference_math left right :
  size left = 64%nat -> size right = 64%nat ->
  rv64_word_barrel false false left right =
    sext_to 64 (take 32 (zeros (to_nat (take 5 right)) ++ take 32 left)).
Proof. intros Left Right. exact (rv64_word_barrel_correct false false left right Left Right). Qed.

Corollary rv64_srlw_reference_math left right :
  size left = 64%nat -> size right = 64%nat ->
  rv64_word_barrel true false left right =
    sext_to 64 (zext_to 32 (drop (to_nat (take 5 right)) (take 32 left))).
Proof. intros Left Right. exact (rv64_word_barrel_correct true false left right Left Right). Qed.

Corollary rv64_sraw_reference_math left right :
  size left = 64%nat -> size right = 64%nat ->
  rv64_word_barrel true true left right =
    sext_to 64 (sext_to 32 (drop (to_nat (take 5 right)) (take 32 left))).
Proof. intros Left Right. exact (rv64_word_barrel_correct true true left right Left Right). Qed.

Print Assumptions rf_shift_word_correct.
Print Assumptions rv64_word_barrel_correct.
Print Assumptions rv64_word_barrel_width.
Print Assumptions rv64_sllw_reference_math.
Print Assumptions rv64_srlw_reference_math.
Print Assumptions rv64_sraw_reference_math.
