From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
Module PCSignExtensionArithmetic.


(* These pure definitions are definitionally the expressions exported by
   CommitPCContract; the generated model is deliberately not imported here. *)
Definition normalized_sign_bit39 pc := firrtl.LoCircuit.LoCircuit.fit (Fuint 1)
 (extract 0 0 (firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (extract 38 38 pc))).
Definition normalized_extension39 pc := firrtl.LoCircuit.LoCircuit.fit (Fuint 64)
 (cat pc (firrtl.LoCircuit.LoCircuit.fit (Fuint 25)
   (if ~~ is_zero (normalized_sign_bit39 pc) then nseq 25 true else nseq 25 false))).
Lemma normalized_sign_bit_msb pc : size pc = 39 ->
 normalized_sign_bit39 pc = [::msb pc].
Proof.
 move=> Width.
 have Top : extract 38 38 pc = [::msb pc].
 { have E := extract_msb pc. by rewrite Width in E. }
 rewrite /normalized_sign_bit39 Top.
 by case: (msb pc).
Qed.
Theorem normalized_extension_is_sext pc : size pc = 39 ->
 normalized_extension39 pc = sext 25 pc.
Proof.
 move=> Width.
 rewrite /normalized_extension39 (normalized_sign_bit_msb pc Width)
   is_zero_singleton negbK.
 have Padding : (if msb pc then nseq 25 true else nseq 25 false) = nseq 25 (msb pc).
 { by case: (msb pc). }
 rewrite Padding (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 25 _ (size_nseq 25 (msb pc))).
 have ExtendedWidth : size (cat pc (nseq 25 (msb pc))) = 64.
 { by rewrite size_cat Width size_nseq. }
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 64 _ ExtendedWidth).
 reflexivity.
Qed.
Print Assumptions normalized_sign_bit_msb.
Print Assumptions normalized_extension_is_sext.
End PCSignExtensionArithmetic.
