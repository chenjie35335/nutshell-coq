From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import MstatusBitProjection CSRDelegationReservedBitsMath.
From NutFixed Require Import TLBAccessedBits.
Module TLBEntryLogic.
Lemma union_good left right:
 TLBAccessedBits.TLBAccessedBits.entry_good left ->TLBAccessedBits.TLBAccessedBits.entry_good right ->
 TLBAccessedBits.TLBAccessedBits.entry_good(LoCircuit.LoCircuit.fit(Fuint 121)(LoFirrtl.ebinop_op Bor(Fuint 121)(Fuint 121)left right)).
Proof.
 move=> Left Right. apply(TLBAccessedBits.TLBAccessedBits.fit_entry_good 121 _ Logic.eq_refl).
 unfold TLBAccessedBits.TLBAccessedBits.entry_good in Left,Right |- *.
 cbn[LoFirrtl.ebinop_op]. rewrite !zext0 !CSRDelegationReservedBitsMath.CSRDelegationReservedBitsMath.nth_or.
 move/orP=>[V|V]; apply/orP; [left; exact(Left V)|right; exact(Right V)].
Qed.
Lemma zero_word width:TLBAccessedBits.TLBAccessedBits.entry_good(zeros width).
Proof.
 unfold TLBAccessedBits.TLBAccessedBits.entry_good,zeros. rewrite nth_nseq.
 case:(52 < width); intros H; discriminate H.
Qed.
Print Assumptions union_good.
End TLBEntryLogic.
