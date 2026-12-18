From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import MstatusBitProjection ParameterizedRFTransitionCone.
Module TLBPackedFlagMath.
Definition packed (ppn addr flag higher:bits) := LoCircuit.LoCircuit.fit(Fuint 121)
 (LoCircuit.LoCircuit.fit(Fuint 60)(addr ++ LoCircuit.LoCircuit.fit(Fuint 28)(ppn ++ flag)) ++ higher).
Lemma accessed (ppn addr flag higher:bits) :
 (size ppn = 20)%nat -> (size addr = 32)%nat -> (nth false flag 6 = true) ->
 nth false(packed ppn addr flag higher)58=true.
Proof.
 move=> P A Flag. unfold packed.
 rewrite(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 121 _ 58 Logic.eq_refl).
 have Size:size(LoCircuit.LoCircuit.fit(Fuint 60)(addr ++ LoCircuit.LoCircuit.fit(Fuint 28)(ppn ++ flag))) = 60.
 { rewrite ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. reflexivity. }
 rewrite nth_cat Size.
 change(nth false(LoCircuit.LoCircuit.fit(Fuint 60)(addr ++ LoCircuit.LoCircuit.fit(Fuint 28)(ppn ++ flag)))58=true).
 rewrite(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 60 _ 58 Logic.eq_refl).
 rewrite nth_cat A.
 change(nth false(LoCircuit.LoCircuit.fit(Fuint 28)(ppn ++ flag))26=true).
 rewrite(MstatusBitProjection.MstatusBitProjection.nth_fit_inside 28 _ 26 Logic.eq_refl).
 rewrite nth_cat P. exact Flag.
Qed.
Print Assumptions accessed.
End TLBPackedFlagMath.
