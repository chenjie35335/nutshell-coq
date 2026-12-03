From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths.
From NutProof Require Import DUTAdd64Cone.
Lemma operand_or_zero_left width word : size word = width -> orB (zeros width) word = word.
Proof. move=> Width. rewrite -Width. exact (or0B word). Qed.
Lemma operand_or_zero_right width word : size word = width -> orB word (zeros width) = word.
Proof. move=> Width. rewrite -Width. exact (orB0 word). Qed.
Definition operand_mask64 enabled word := if enabled then low 64 word else zeros 64.
Lemma operand_mask64_size enabled word : size (operand_mask64 enabled word) = 64.
Proof. destruct enabled; cbn[operand_mask64]; [exact (size_low _ _)|exact (size_zeros _)]. Qed.
Theorem operand_forward_mux ex wb exdata wbdata rfdata :
 orB (orB (orB (zeros 64) (operand_mask64 ex exdata))
 (operand_mask64 (wb && ~~ex) wbdata))
 (operand_mask64 (~~ex && ~~wb) rfdata) =
 low 64 (if ex then exdata else if wb then wbdata else rfdata).
Proof.
 destruct ex,wb; cbn[operand_mask64 andb negb].
 all: repeat first [rewrite (operand_or_zero_left _ _ (size_low _ _)) |
 rewrite (operand_or_zero_right _ _ (size_low _ _)) |
 rewrite (operand_or_zero_left _ _ (size_zeros _))].
 all: reflexivity.
Qed.
Print Assumptions operand_forward_mux.
