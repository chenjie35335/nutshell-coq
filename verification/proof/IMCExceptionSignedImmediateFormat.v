From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module IMCExceptionSignedImmediateFormat.
(* Pure address representation. No DUT, pipeline, event or register premise. *)
Definition canonical39 word : Prop := size word=64 /\
 high 25 word=(if is_zero(extract 38 38 word) then zeros 25 else ones 25).
Lemma sign_low39 word : extract 38 38(low 39 word)=extract 38 38 word.
Proof. unfold extract. by rewrite low_low. Qed.
Lemma from_sign word : size word=39 -> canonical39(sext 25 word).
Proof.
 move=>Width. split;first by rewrite size_sext Width.
 have Sign:=extract_msb word. rewrite Width in Sign.
 change(extract 38 38 word=[::msb word]) in Sign.
 rewrite -sign_low39 /sext (@high_size_cat 25 _ _ (size_copy 25 (msb word)))
   (@low_size_cat 39 _ _ Width) Sign.
 by case:(msb word).
Qed.
Lemma from_payload payload : size payload = 12 -> canonical39(sext 52 payload).
Proof.
 move=>Width. change(canonical39(sext(25+27)payload)).
 rewrite -sext_sext. apply from_sign. by rewrite size_sext Width.
Qed.
End IMCExceptionSignedImmediateFormat.
