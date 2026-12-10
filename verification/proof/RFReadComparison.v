From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr.
From NutProof Require Import ParameterizedRFTransitionCone.
Module RFReadComparison.
Lemma encoded_five_equal i j : i < 32 -> j < 32 ->
 (from_nat 5 i == from_nat 5 j) = (i == j).
Proof.
 intros I J. apply/idP/idP; move/eqP=> Equal; apply/eqP.
 - have E := f_equal to_nat Equal.
   rewrite (@to_nat_from_nat_bounded 5 i I) (@to_nat_from_nat_bounded 5 j J) in E. exact E.
 - by rewrite Equal.
Qed.

(* Precise padding is inherited from the shared RF transition comparison:
   literal width may be 1..5, whereas the actual decoded source is 5 bits. *)
Theorem formal_comparison_index choices phase path root children te store p selected :
 TE.vtyp (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) te = Fuint 5 ->
 Store.acc (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) store = from_nat 5 selected ->
 size (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) =
   ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p ->
 ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p <= 5 ->
 zext (5 - ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal_width p)
   (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_literal p) =
   from_nat 5 (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p) ->
 selected < 32 -> ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p < 32 ->
 LoFormalExpr.LoFormalExpr.formal_value_at choices phase path root children
   (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison p) store te =
 Some [::ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_index p == selected].
Proof.
 intros SourceType Value Width Bound Encoding SelectedBound IndexBound.
 have Free : LoFormalExpr.LoFormalExpr.invalid_free
   (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison p) = true by reflexivity.
 destruct (LoFormalExpr.LoFormalExpr.invalid_free_agreement _ Free choices phase path root children store te Store.empty)
   as [word [Formal Legacy]].
 have Raw : LoCircuit.LoCircuit.value (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison p) store te = word.
 { unfold LoCircuit.LoCircuit.value. by rewrite Legacy. }
 have SourceWidth : size (Store.acc
   (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.rf_destination p) store) = 5.
 { by rewrite Value size_from_nat. }
 rewrite Formal -Raw.
 rewrite (ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.comparison_normalized
   p te store SourceType SourceWidth Width Bound Encoding).
 rewrite Value (encoded_five_equal selected _ SelectedBound IndexBound) eq_sym.
 reflexivity.
Qed.
Print Assumptions formal_comparison_index.
End RFReadComparison.
