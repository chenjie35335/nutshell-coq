From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require FrontendIMCLegalInstructionDomain FrontendIMNonAtomicOpcode.
Module FrontendIMCLegalNonAtomicOpcode.
Theorem imc_non_atomic word:
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.imc_word word ->
 low 7 word <> from_nat 7 47.
Proof.
 move=>[IM|Compressed].
 - exact(FrontendIMNonAtomicOpcode.FrontendIMNonAtomicOpcode.im_non_atomic word IM).
 - have Different:=FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.c_word_low_two word Compressed.
   move=>Equal. have Low:=f_equal(low 2)Equal.
   rewrite(low_low _(Logic.eq_refl true:2<=7))in Low.
   change(low 2 word=ones 2)in Low.
   by rewrite Low eqxx in Different.
Qed.

End FrontendIMCLegalNonAtomicOpcode.
