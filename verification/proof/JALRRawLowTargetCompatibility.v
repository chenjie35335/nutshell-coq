From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module JALRRawLowTargetCompatibility.
Definition clear64(word:bits):bits:=[::false]++droplsb(low 64 word).
Lemma cleared_extract word:
 [::false]++extract 63 1(low 64 word)=clear64 word.
Proof.
 have Drop:=@extract_droplsb(low 64 word)ltac:(by rewrite size_low).
 rewrite size_low in Drop. by rewrite Drop.
Qed.
Theorem low39_compatible_iff word:
 (low 39 word=low 39(clear64 word)<->extract 0 0 word=[::false]).
Proof.
 have Width:size(low 64 word)= 64:=size_low _ _.
 destruct(low 64 word)as[|bit tail]eqn:Word;first discriminate Width.
 have Low:=f_equal(low 39)Word.
 rewrite(low_low _ (Logic.eq_refl true:39<=64))in Low.
 have Bit:extract 0 0 word=[::bit].
 { rewrite -(@low_as_extract 1 _ Logic.eq_refl) -(low_low word(Logic.eq_refl true:1<=64))Word low1_cons. reflexivity. }
 rewrite Low Bit /clear64 Word.
 cbn[droplsb splitlsb split_head]. rewrite !low_cons.
 destruct bit;split;move=>Equal;try discriminate Equal;reflexivity.
Qed.
Lemma clear64_size word:size(clear64 word)= 64.
Proof. by rewrite /clear64 seq.size_cat /= size_droplsb size_low. Qed.
Lemma clear64_low64 word:low 64(clear64 word)=clear64 word.
Proof. rewrite -{1}(clear64_size word). exact(low_size _). Qed.
Definition canonical39(word:bits):Prop:=
 high 25(low 64 word)=copy 25(msb(low 39 word)).
Theorem canonical_sign_extension_iff word:
 (sext 25(low 39 word)=low 64 word <->canonical39 word).
Proof.
 split.
 - move=>Same. have Upper:=f_equal(high 25)Same.
   rewrite /sext(@high_size_cat 25 _ _ (size_copy 25 _))in Upper.
   exact(Logic.eq_sym Upper).
 - move=>Upper. rewrite /sext -Upper.
   have Split:=@cat_low_high(low 64 word)39 25 ltac:(by rewrite size_low).
   by rewrite(low_low _ (Logic.eq_refl true:39<=64))in Split.
Qed.
Lemma clear64_identity_iff word:
 (clear64 word=low 64 word <->extract 0 0 word=[::false]).
Proof.
 have Width:size(low 64 word)= 64:=size_low _ _.
 destruct(low 64 word)as[|bit tail]eqn:Word;first discriminate Width.
 have Bit:extract 0 0 word=[::bit].
 { rewrite -(@low_as_extract 1 _ Logic.eq_refl) -(low_low word(Logic.eq_refl true:1<=64))Word low1_cons. reflexivity. }
 rewrite Bit /clear64 Word. cbn[droplsb splitlsb split_head].
 destruct bit;split;move=>Equal;try discriminate Equal;reflexivity.
Qed.
Theorem full_observation_compatible_iff word:
 (sext 25(low 39 word)=clear64 word <->
 extract 0 0 word=[::false] /\canonical39 word).
Proof.
 split.
 - move=>Same. have Low:=f_equal(low 39)Same.
   rewrite /sext(@low_size_cat 39 _ _ (size_low _ _))in Low.
   have Even:=proj1(low39_compatible_iff word)Low.
   have Clear:=proj2(clear64_identity_iff word)Even.
   rewrite Clear in Same.
   exact(conj Even(proj1(canonical_sign_extension_iff word)Same)).
 - move=>[Even Canonical]. rewrite(proj2(clear64_identity_iff word)Even).
   exact(proj2(canonical_sign_extension_iff word)Canonical).
Qed.
End JALRRawLowTargetCompatibility.
Print Assumptions JALRRawLowTargetCompatibility.low39_compatible_iff.
Print Assumptions JALRRawLowTargetCompatibility.full_observation_compatible_iff.
