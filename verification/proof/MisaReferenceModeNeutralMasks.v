From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From NutProof Require MisaCompatibilityMasks MscratchWDataMath CSRDelegationReservedBitsMath CSRProofSupportMscratchCoveredRMWMath.
Module MisaReferenceModeNeutralMasks.
Module K:=MisaCompatibilityMasks.MisaCompatibilityMasks.
Module N:=CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.
Module B:=CSRProofSupportMscratchCoveredRMWMath.CSRProofSupportMscratchCoveredRMWMath.
Lemma or_comm64 old source:size old = 64 ->size source = 64 ->orB old source=orB source old.
Proof.
 move=>WO WS. apply(@eq_from_nth _ false);first by rewrite !size_orB WO WS.
 move=>index Bound. by rewrite !N.nth_or orbC.
Qed.
Lemma clear_zero64 source:size source = 64 ->andB(zeros 64)(invB source)=zeros 64.
Proof.
 move=>WS. apply(@eq_from_nth _ false);first by rewrite size_andB size_zeros size_invB WS maxnn.
 move=>index Bound. by rewrite N.nth_and !B.nth_zeros_any andFb.
Qed.
(* These are exact local compatibility conclusions for the reachable
   pre-reset mode0. They impose no mode64 or privileged-mode profile. *)
Theorem set_mode_zero_compatible old source:size old = 64 ->size source = 64 ->
 (orB old source=orB(zeros 64)source <->andB old(invB source)=zeros 64).
Proof.
 move=>WO WS. rewrite(MscratchWDataMath.MscratchWDataMath.or_zero_left source WS)(or_comm64 old source WO WS).
 exact(K.rmw_hold_mask true source old WS WO).
Qed.
Theorem clear_mode_zero_compatible old source:size old = 64 ->size source = 64 ->
 (andB old(invB source)=andB(zeros 64)(invB source) <->andB old(invB source)=zeros 64).
Proof. move=>WO WS. by rewrite(clear_zero64 source WS). Qed.
Print Assumptions set_mode_zero_compatible.
Print Assumptions clear_mode_zero_compatible.
End MisaReferenceModeNeutralMasks.
