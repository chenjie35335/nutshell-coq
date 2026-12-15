From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require JALRRawLowTargetCompatibility.
Module JALRNormalizedTargetArithmetic.

Definition clear39(word:bits):bits:=false::behead(low 39 word).
Lemma clear39_low64 word:clear39 word=low 39(NutProof.JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.clear64 word).
Proof.
 have Width:size(low 64 word)= 64 by rewrite size_low.
 unfold clear39,NutProof.JALRRawLowTargetCompatibility.JALRRawLowTargetCompatibility.clear64.
 rewrite -(low_low word(erefl true:39<=64)).
 destruct(low 64 word)as[|bit tail]eqn:Word;first discriminate Width.
 rewrite !low_cons. reflexivity.
Qed.
Lemma clear39_low39 word:clear39(low 39 word)=clear39 word.
Proof. by rewrite/clear39(low_low _(leqnn 39)). Qed.
Print Assumptions clear39_low64.
End JALRNormalizedTargetArithmetic.
