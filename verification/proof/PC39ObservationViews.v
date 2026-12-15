From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From NutProof Require RFIndexedView DecoderMaskLift32.
Module PC39ObservationViews.

(* This is a property of the requested observation, not of execution PCs. *)
Definition within39 kind:Prop:=match kind with
 |NutProof.RFIndexedView.RFIndexedView.Full64=>False
 |NutProof.RFIndexedView.RFIndexedView.Low32|NutProof.RFIndexedView.RFIndexedView.Low5|NutProof.RFIndexedView.RFIndexedView.Low6=>True
 |NutProof.RFIndexedView.RFIndexedView.Mask mask=>high 25(low 64 mask)=zeros 25 end.
Lemma low39_entails n left right:
 n<=39 ->low 39 left=low 39 right ->low n left=low n right.
Proof.
 move=>Bound Same.
 rewrite -(low_low left Bound) -(low_low right Bound) Same. reflexivity.
Qed.
Lemma mask_form mask:
 high 25(low 64 mask)=zeros 25 ->low 64 mask=low 39 mask++zeros 25.
Proof.
 move=>Supported.
 have Split:=Logic.eq_sym(@cat_low_high(low 64 mask)39 25 ltac:(by rewrite size_low)).
 by rewrite(low_low _ (erefl true:39<=64))Supported in Split.
Qed.
Lemma masked39 word mask:
 andB(low 64 word)(low 39 mask++zeros 25)=andB(low 39 word)(low 39 mask)++zeros 25.
Proof.
 have Split:=Logic.eq_sym(@cat_low_high(low 64 word)39 25 ltac:(by rewrite size_low)).
 rewrite(low_low _ (erefl true:39<=64))in Split.
 have Same:size(low 39 word)=size(low 39 mask)by rewrite !size_low.
 rewrite {1}Split(DecoderMaskLift32.DecoderMaskLift32.and_cat_same _ _ _ _ Same).
 have Zero:=andB0(high 25(low 64 word)). rewrite size_high in Zero.
 by rewrite Zero.
Qed.
Theorem low39_project kind left right:
 within39 kind ->low 39 left=low 39 right ->NutProof.RFIndexedView.RFIndexedView.project kind left=NutProof.RFIndexedView.RFIndexedView.project kind right.
Proof.
 destruct kind;cbn[within39 NutProof.RFIndexedView.RFIndexedView.project].
 - contradiction.
 - move=>_ Same. exact(low39_entails 32 _ _ (erefl true:32<=39)Same).
 - move=>_ Same. exact(low39_entails 5 _ _ (erefl true:5<=39)Same).
 - move=>_ Same. exact(low39_entails 6 _ _ (erefl true:6<=39)Same).
 - move=>Supported Same. by rewrite(mask_form _ Supported)!masked39 Same.
Qed.
Print Assumptions low39_project.
End PC39ObservationViews.
