From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Word32SignExtensionFacts.
Module SRLWArithmeticFacts.

Definition unword left right:=low 64(LoFirrtl.ebinop_op Bdshr(Fuint 64)(Fuint 6)(zext 32(low 32 left))(zext 1(low 5 right))).
Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.ebinop_op Bdshr(Fuint 32)(Fuint 5)(low 32 left)(low 5 right)).
Lemma low32_zero_shift amount word:size word=32 ->low 32(shrB amount(zext 32 word))=shrB amount word.
Proof.
 move=>Width.
 apply to_Zpos_inj_ss;first by rewrite size_low size_shrB Width.
 rewrite -(@to_Zpos_mod_pow2(shrB amount(zext 32 word))32)!to_Zpos_shrB to_Zpos_zext.
 rewrite -(to_Zpos_shrB amount word).
 apply Z.mod_small. split;first exact(@to_Zpos_ge0 _).
 have Bound:=to_Zpos_bounded(shrB amount word). by rewrite size_shrB Width in Bound.
Qed.
Theorem word_shift left right:NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(unword left right)=calculate left right.
Proof.
 unfold unword,calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate.
 rewrite(low_low _ (Logic.eq_refl true:32<=64)).
 cbn[LoFirrtl.ebinop_op]. rewrite !to_nat_zext.
 rewrite(low32_zero_shift _ _ (size_low 32 left)).
 have Width:size(shrB(to_nat(take 5 right))(low 32 left))=32 by rewrite size_shrB size_low.
 have Keep:low 32(shrB(to_nat(take 5 right))(low 32 left))=shrB(to_nat(take 5 right))(low 32 left) by rewrite -{1}Width low_size.
 by rewrite Keep.
Qed.
End SRLWArithmeticFacts.
