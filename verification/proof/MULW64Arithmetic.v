From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
From NutProof Require MUL64Arithmetic.
From NutProof Require Word32SignExtensionFacts.
Module MULW64Arithmetic.
Definition calculate left right:=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(MUL64Arithmetic.MUL64Arithmetic.calculate left right).
Lemma low32_product left right:
 low 32(MUL64Arithmetic.MUL64Arithmetic.calculate left right)=low 32(full_mul(low 32 left)(low 32 right)).
Proof.
 rewrite /MUL64Arithmetic.MUL64Arithmetic.calculate (low_low _ (Logic.eq_refl true:32<=64)).
 apply to_Zpos_inj_ss;first by rewrite !size_low.
 rewrite -!(@to_Zpos_mod_pow2 _ 32) !to_Zpos_full_mul.
 rewrite {1}Z.mul_mod;last discriminate.
 rewrite(@to_Zpos_mod_pow2 (low 64 left)32)(@to_Zpos_mod_pow2 (low 64 right)32).
 rewrite !(low_low _ (Logic.eq_refl true:32<=64)). reflexivity.
Qed.
Lemma reference32 left right:
 calculate left right=Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(full_mul(low 32 left)(low 32 right)).
Proof. by rewrite /calculate /Word32SignExtensionFacts.Word32SignExtensionFacts.calculate low32_product. Qed.
Print Assumptions low32_product.
Print Assumptions reference32.
End MULW64Arithmetic.
