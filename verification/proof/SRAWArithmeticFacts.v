From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Word32SignExtensionFacts SLLWArithmeticFacts.
Module SRAWArithmeticFacts.

Definition unword left right:=low 64(LoFirrtl.ebinop_op Bdshr(Fsint 64)(Fuint 6)(sext 32(low 32 left))(zext 1(low 5 right))).
Definition calculate left right:=NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(LoFirrtl.ebinop_op Bdshr(Fsint 32)(Fuint 5)(low 32 left)(low 5 right)).
Lemma signed_fit width word:size word=width ->LoCircuit.LoCircuit.fit(Fsint width)word=word.
Proof. move=>Width. rewrite /LoCircuit.LoCircuit.fit /= Width subnn sext0. by rewrite -Width take_size. Qed.
Lemma sar_sext amount word:size word=32 ->sarB amount(sext 32 word)=sext 32(sarB amount word).
Proof.
 move=>Width. apply to_Z_inj_ss;first by rewrite !size_sarB !size_sext !size_sarB Width.
 rewrite to_Z_sarB;last by rewrite size_sext Width.
 rewrite !to_Z_sext to_Z_sarB;last by rewrite Width.
 reflexivity.
Qed.
Theorem word_shift left right:NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate(unword left right)=calculate left right.
Proof.
 unfold unword,calculate,NutProof.Word32SignExtensionFacts.Word32SignExtensionFacts.calculate.
 rewrite(low_low _ (Logic.eq_refl true:32<=64)).
 cbn[LoFirrtl.ebinop_op]. rewrite !to_nat_zext.
 rewrite(sar_sext _ _ (size_low 32 left)).
 have Width:size(sarB(to_nat(take 5 right))(low 32 left))=32 by rewrite size_sarB size_low.
 have Keep:low 32(sarB(to_nat(take 5 right))(low 32 left))=sarB(to_nat(take 5 right))(low 32 left) by rewrite -{1}Width low_size.
 by rewrite /sext (@low_size_cat 32 _ _ Width) Keep.
Qed.
End SRAWArithmeticFacts.
