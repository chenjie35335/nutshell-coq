From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require Import DecoderMaskProjection.
Module DecoderMaskExtract.
Lemma drop_andB_same_size n a b : size a=size b -> drop n (andB a b)=andB (drop n a) (drop n b).
Proof.
 elim:n a b=>[a b|n IH a b]; first by rewrite !drop0.
 destruct a as [|x a],b as [|y b]; intro Width; try discriminate; first reflexivity.
 have Tail:size a=size b by injection Width.
 rewrite andB_cons /=. exact (IH _ _ Tail).
Qed.
Lemma high_andB_same_size n a b : size a=size b -> n<=size a -> high n (andB a b)=andB (high n a) (high n b).
Proof.
 intros Width Bound. have Zero:n-size a=0 by apply/eqP; rewrite subn_eq0.
 unfold high. rewrite size_andB -Width maxnn Zero /=. apply drop_andB_same_size. exact Width.
Qed.
Lemma extract_andB hi lo a b : extract hi lo (andB a b)=andB (extract hi lo a) (extract hi lo b).
Proof.
 unfold extract. rewrite DecoderMaskProjection.DecoderMaskProjection.low_andB.
 apply high_andB_same_size.
 - by rewrite !size_low.
 - by rewrite size_low leq_add2r leq_subr.
Qed.
Theorem fitted_masked_match_field hi lo width word mask literal :
 hi<width -> extract hi lo mask=ones (hi-lo+1) -> literal=low width (andB word mask) ->
 extract hi lo word=extract hi lo literal.
Proof.
 intros Bound Mask Match.
 have Bound':hi+1<=width by rewrite addn1.
 rewrite Match /extract (low_low _ Bound').
 change (extract hi lo word=extract hi lo (andB word mask)).
 rewrite extract_andB Mask.
 have Keep:=andB1 (extract hi lo word). rewrite size_extract in Keep. symmetry. exact Keep.
Qed.
Print Assumptions extract_andB.
Print Assumptions fitted_masked_match_field.
End DecoderMaskExtract.
