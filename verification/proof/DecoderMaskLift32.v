From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
Module DecoderMaskLift32.
Lemma and_cat_same a b c d:size a=size c ->andB(a++b)(c++d)=andB a c++andB b d.
Proof.
 elim:a c=>[|x a IH][|y c]Width;try discriminate Width;first reflexivity.
 have Tail:size a=size c by injection Width.
 rewrite !andB_cons(IH c Tail). reflexivity.
Qed.
Lemma masked64 word mask:size word= 64 ->size mask= 32 ->
 andB word(mask++zeros 32)=andB(low 32 word)mask++zeros 32.
Proof.
 move=>Word Mask.
 have Split:word=low 32 word++high 32 word.
 { symmetry. apply cat_low_high. exact(esym Word). }
 have Same:size(low 32 word)=size mask by rewrite size_low Mask.
 rewrite {1}Split(@and_cat_same (low 32 word)(high 32 word)mask(zeros 32)Same).
 have High:andB(high 32 word)(zeros 32)=zeros 32.
 { have Zero:=andB0(high 32 word). rewrite size_high in Zero. exact Zero. }
 by rewrite High.
Qed.
End DecoderMaskLift32.
Print Assumptions DecoderMaskLift32.masked64.
