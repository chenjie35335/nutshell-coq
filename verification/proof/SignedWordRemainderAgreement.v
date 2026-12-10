From Coq Require Import ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require Word32SignExtensionFacts ReferenceREMWCoreArithmetic.
Module SignedWordRemainderAgreement.
Module W:=Word32SignExtensionFacts.Word32SignExtensionFacts.
Module Q:=ReferenceREMWCoreArithmetic.ReferenceREMWCoreArithmetic.
Theorem widened_remainder left right:
 sremB(W.calculate left)(W.calculate right)=sext 32(sremB(low 32 left)(low 32 right)).
Proof.
 have SmallSize:size(sremB(low 32 left)(low 32 right))=32 by rewrite size_sremB size_low.
 have Small:=@to_Z_sremB_full(low 32 left)(low 32 right)ltac:(by rewrite size_low)ltac:(by rewrite !size_low).
 have Wide:=@to_Z_sremB_full(W.calculate left)(W.calculate right)ltac:(by rewrite W.width)ltac:(by rewrite !W.width).
 apply to_Z_inj_ss;first by rewrite size_sremB W.width size_sext SmallSize.
 rewrite to_Z_sext Wide Small /W.calculate !to_Z_sext. reflexivity.
Qed.
Theorem actual_word_remainder left right:
 W.calculate(sremB(W.calculate left)(W.calculate right))=W.calculate(Q.calculate left right).
Proof.
 have SmallSize:size(sremB(low 32 left)(low 32 right))=32 by rewrite size_sremB size_low.
 have Low:low 32(sremB(W.calculate left)(W.calculate right))=sremB(low 32 left)(low 32 right).
 { rewrite widened_remainder /sext. exact(@low_size_cat 32 _ _ SmallSize). }
 rewrite /W.calculate Low /Q.calculate(low_low _ (leqnn 32)).
 have Keep:low 32(sremB(low 32 left)(low 32 right))=sremB(low 32 left)(low 32 right)by rewrite -{1}SmallSize low_size.
 by rewrite Keep.
Qed.
Print Assumptions widened_remainder.
Print Assumptions actual_word_remainder.
End SignedWordRemainderAgreement.
