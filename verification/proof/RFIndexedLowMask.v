From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require RFIndexedView DecoderMaskLift32.
Module RFIndexedLowMask.

Definition mask n:=ones n++zeros(64-n).
Definition requested n:=NutProof.RFIndexedView.RFIndexedView.Mask(mask n).
Theorem project n word:n<=64 ->NutProof.RFIndexedView.RFIndexedView.project(requested n)word=low n word++zeros(64-n).
Proof.
 move=>Bound.
 have MaskSize:size(mask n)=64 by rewrite /mask size_cat size_ones size_zeros subnKC.
 have LowMask:low 64(mask n)=mask n by rewrite -{1}MaskSize low_size.
 have Split:low 64 word=low n(low 64 word)++high(64-n)(low 64 word).
 { symmetry. apply cat_low_high. by rewrite size_low subnKC. }
 unfold NutProof.RFIndexedView.RFIndexedView.project,requested. rewrite LowMask {1}Split.
 have Width:size(low n(low 64 word))=size(ones n)by rewrite size_low size_ones.
 rewrite /mask(@DecoderMaskLift32.DecoderMaskLift32.and_cat_same _ _ _ _ Width)(low_low _ Bound).
 have Keep:=andB1(low n word). rewrite size_low in Keep.
 have Clear:=andB0(high(64-n)(low 64 word)). rewrite size_high in Clear.
 by rewrite Keep Clear.
Qed.
Theorem equality_low n left right:n<=64 ->
 NutProof.RFIndexedView.RFIndexedView.project(requested n)left=NutProof.RFIndexedView.RFIndexedView.project(requested n)right ->low n left=low n right.
Proof.
 move=>Bound Equal. have Taken:=f_equal(low n)Equal.
 rewrite !project // (@low_size_cat n(low n left)(zeros(64-n))(size_low n left))
 (@low_size_cat n(low n right)(zeros(64-n))(size_low n right))in Taken. exact Taken.
Qed.
Theorem low_equality n left right:n<=64 ->low n left=low n right ->
 NutProof.RFIndexedView.RFIndexedView.project(requested n)left=NutProof.RFIndexedView.RFIndexedView.project(requested n)right.
Proof. move=>Bound Equal. by rewrite !project // Equal. Qed.
End RFIndexedLowMask.
