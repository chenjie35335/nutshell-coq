From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ParameterizedRFTransitionCone.
Module ScoreboardBusyBitFacts.




(* Pure copies of the lowered expressions, connected by definitional equality
   in the actual-view wrapper. No generated model is imported here. *)
Definition clear_low_bit word := firrtl.LoCircuit.LoCircuit.fit (Fuint 32)
 (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bcat (Fuint 31) (Fuint 1)
   (firrtl.LoCircuit.LoCircuit.fit (Fuint 31) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op (Uextr 31 1) (Fuint 32) word)) [::false]).
Definition normal_update busy set clear := clear_low_bit
 (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bor (Fuint 32) (Fuint 32)
   (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Band (Fuint 32) (Fuint 32) busy
     (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op Unot (Fuint 32) clear)))) set)).
Definition flush_update busy := clear_low_bit
 (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Bor (Fuint 32) (Fuint 1)
   (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op Band (Fuint 32) (Fuint 32) busy
     (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op Unot (Fuint 32) (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (nseq 32 true)))))) [::false])).

Lemma nth_and_bits a b i : i < size a ->
 nth false (andB a b) i = nth false a i && nth false b i.
Proof.
 move=> Bound. rewrite /andB /lift0 /lift.
 rewrite (nth_map (false,false)); last by rewrite size_extzip; exact (leq_trans Bound (leq_maxl _ _)).
 by rewrite nth_extzip.
Qed.
Lemma nth_or_bits a b i : i < size a ->
 nth false (orB a b) i = nth false a i || nth false b i.
Proof.
 move=> Bound. rewrite /orB /lift0 /lift.
 rewrite (nth_map (false,false)); last by rewrite size_extzip; exact (leq_trans Bound (leq_maxl _ _)).
 by rewrite nth_extzip.
Qed.
Lemma nth_inv_bits a i : i < size a ->
 nth false (invB a) i = ~~ nth false a i.
Proof. move=> Bound. by rewrite /invB (nth_map false). Qed.
Lemma clear_low_bit_form word : size word = 32 ->
 clear_low_bit word = false :: drop 1 word.
Proof.
 move=> Width. unfold clear_low_bit.
 cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op].
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 31 _ (size_extract 31 1 word)).
 rewrite (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 32 _); last by rewrite /cat /= size_extract.
 rewrite /cat /= /extract /high size_low.
 change (false :: drop 1 (low 32 word) = false :: drop 1 word).
 by rewrite -{1}Width low_size.
Qed.
Lemma normal_update_form busy set clear :
 size busy = 32 -> size set = 32 -> size clear = 32 ->
 normal_update busy set clear = false :: drop 1 (orB (andB busy (invB clear)) set).
Proof.
 move=> BW SW CW.
 have IW : size (invB clear) = 32 by rewrite size_invB CW.
 have AW : size (andB busy (invB clear)) = 32 by rewrite size_andB BW IW.
 have OW : size (orB (andB busy (invB clear)) set) = 32 by rewrite size_orB AW SW.
 unfold normal_update. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op].
 rewrite !zext0 (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 32 _ IW) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 32 _ AW) (NutProof.ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_at_width 32 _ OW).
 exact (clear_low_bit_form _ OW).
Qed.
Lemma flush_update_zero busy : size busy = 32 ->
 flush_update busy = nseq 32 false.
Proof.
 move=> BW.
 have AndZero : andB busy (zeros 32) = zeros 32 by rewrite -BW andB0.
 unfold flush_update. cbn [firrtl.Firrtl_with_implicit_widths.LoFirrtl.ebinop_op firrtl.Firrtl_with_implicit_widths.LoFirrtl.eunop_op]. rewrite !zext0.
 change (clear_low_bit (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (orB
   (firrtl.LoCircuit.LoCircuit.fit (Fuint 32) (andB busy (zeros 32))) (zeros 32))) = nseq 32 false).
 by rewrite AndZero.
Qed.
Lemma normal_bit_zero busy set clear :
 size busy = 32 -> size set = 32 -> size clear = 32 ->
 nth false (normal_update busy set clear) 0 = false.
Proof. move=> BW SW CW. by rewrite (normal_update_form busy set clear BW SW CW). Qed.
Local Opaque normal_update andB orB invB.
Lemma normal_bit busy set clear i :
 size busy = 32 -> size set = 32 -> size clear = 32 ->
 0 < i -> i < 32 ->
 nth false (normal_update busy set clear) i =
 (nth false busy i && ~~ nth false clear i) || nth false set i.
Proof.
 move=> BW SW CW. case: i => [|i] //=.
 move=> _ Bound.
 rewrite (normal_update_form busy set clear BW SW CW) /= nth_drop add1n.
 rewrite nth_or_bits; last by rewrite size_andB BW size_invB CW.
 rewrite nth_and_bits; last by rewrite BW.
 by rewrite nth_inv_bits // CW.
Qed.
Lemma normal_set_wins busy set clear i :
 size busy = 32 -> size set = 32 -> size clear = 32 ->
 0 < i -> i < 32 -> nth false set i = true ->
 nth false (normal_update busy set clear) i = true.
Proof.
 move=> BW SW CW Positive Bound SetBit.
 by rewrite (normal_bit busy set clear i BW SW CW Positive Bound) SetBit orbT.
Qed.
Lemma normal_preserves_unmasked busy set clear i :
 size busy = 32 -> size set = 32 -> size clear = 32 ->
 0 < i -> i < 32 -> nth false clear i = false -> nth false set i = false ->
 nth false (normal_update busy set clear) i = nth false busy i.
Proof.
 move=> BW SW CW Positive Bound ClearBit SetBit.
 by rewrite (normal_bit busy set clear i BW SW CW Positive Bound) ClearBit SetBit /= andbT orbF.
Qed.
Print Assumptions flush_update_zero.
Print Assumptions normal_bit_zero.
Print Assumptions normal_bit.
Print Assumptions normal_set_wins.
Print Assumptions normal_preserves_unmasked.
End ScoreboardBusyBitFacts.
