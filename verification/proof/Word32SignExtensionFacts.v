From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From nbits Require Import NBits.
Module Word32SignExtensionFacts.
Definition calculate word:=sext 32(low 32 word).
Lemma width word:size(calculate word)=64.
Proof. by rewrite /calculate size_sext size_low. Qed.
Lemma low64 word:low 64(calculate word)=calculate word.
Proof. rewrite -(width word). exact(low_size _). Qed.
Lemma concrete word:
 cat(low 32 word)(if is_zero(extract 0 0(extract 31 31(low 32 word)))then zeros 32 else ones 32)=calculate word.
Proof.
 have Sign:extract 31 31(low 32 word)=[::msb(low 32 word)].
 { have S:=extract_msb(low 32 word). rewrite size_low in S. exact S. }
 rewrite Sign /calculate /sext .
 case E:(msb(low 32 word));cbn[extract low high is_zero zeros ones copy];reflexivity.
Qed.
Print Assumptions concrete.
End Word32SignExtensionFacts.
