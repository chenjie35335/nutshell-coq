From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import MstatusBitProjection CSRDelegationReservedBitsMath.
Module TLBAccessedBits.
Definition flag_good (word:bits) := nth false word 0=true -> nth false word 6=true.
Definition entry_good (word:bits) := nth false word 52=true -> nth false word 58=true.
Definition accessed_mask : bits := [::false;false;false;false;false;false;true;false].
Lemma masked_accessed word :
 nth false (LoCircuit.LoCircuit.fit(Fuint 8)
 (LoFirrtl.ebinop_op Bor (Fuint 8)(Fuint 8) accessed_mask word)) 6=true.
Proof.
 rewrite (MstatusBitProjection.MstatusBitProjection.nth_fit_inside 8 _ 6 Logic.eq_refl).
 cbn[LoFirrtl.ebinop_op]. rewrite !zext0 CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.nth_or.
 reflexivity.
Qed.
Lemma masked_good word : flag_good (LoCircuit.LoCircuit.fit(Fuint 8)
 (LoFirrtl.ebinop_op Bor (Fuint 8)(Fuint 8) accessed_mask word)).
Proof. intros _. exact(masked_accessed word). Qed.
Lemma fit_entry_good width word : 58 < width -> entry_good word ->
 entry_good(LoCircuit.LoCircuit.fit(Fuint width)word).
Proof.
 move=> Bound Good. have Small:52<width.
 { exact(leq_ltn_trans (erefl true : 52<=58)Bound). }
 unfold entry_good in Good |- *.
 rewrite (MstatusBitProjection.MstatusBitProjection.nth_fit_inside width word 52 Small)
 (MstatusBitProjection.MstatusBitProjection.nth_fit_inside width word 58 Bound). exact Good.
Qed.
Lemma zero_entry : entry_good (zeros 121).
Proof. unfold entry_good. vm_compute. intros H. discriminate H. Qed.
Lemma mux_entry (b:bool) left right : entry_good left -> entry_good right ->
 entry_good(LoCircuit.LoCircuit.fit(Fuint 121)(if b then left else right)).
Proof.
 move=> Left Right. apply(fit_entry_good 121 _ Logic.eq_refl).
 destruct b; assumption.
Qed.
Lemma packed_entry lower flags higher : size lower=52 -> size flags=8 -> flag_good flags ->
 entry_good(LoCircuit.LoCircuit.fit(Fuint 121)(lower ++ flags ++ higher)).
Proof.
 move=> Lower Flags Good. apply(fit_entry_good 121 _ Logic.eq_refl).
 unfold entry_good. rewrite !nth_cat Lower Flags.
 exact Good.
Qed.
Print Assumptions masked_good.
Print Assumptions packed_entry.
End TLBAccessedBits.
