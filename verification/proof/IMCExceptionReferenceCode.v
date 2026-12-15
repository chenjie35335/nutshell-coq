From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMCExceptionReferenceEvent IMCExceptionReferenceCause.
Module IMCExceptionReferenceCode.
Import ActualRegisterLane.ActualRegisterLane.
Import ActualFlatEdgeView.ActualFlatEdgeView.
Import IMCExceptionReferenceEvent.IMCExceptionReferenceEvent.
Import IMCExceptionReferenceCause.IMCExceptionReferenceCause.
Local Opaque TE.vtyp.

Section Actual.
Context {choices phase previous inputs states}
 (reference:edge_view choices phase previous inputs states).
Local Notation r := (lane_store reference).
Theorem reference_code :
 is_zero (Store.acc 9772%num r)=false -> is_zero (Store.acc 14810%num r)=false ->
 is_zero (Store.acc 14872%num r)=true -> Store.acc 14551%num r=from_nat 8 64 ->
 Store.acc 8912%num r=zext 58 (low 6 (Store.acc 14917%num r)).
Proof.
 move=>Valid Event Machine Xlen.
 have Active:ReferenceEventLocalEffects.ReferenceEventLocalEffects.active reference=true
   by rewrite /ReferenceEventLocalEffects.ReferenceEventLocalEffects.active Valid Event.
 rewrite (event_cause reference) Active Machine
   (wire reference 28 8984%num 9818%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (wire reference 27 9818%num 10190%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (alias reference 10 10190%num 14881%num Logic.eq_refl Logic.eq_refl Logic.eq_refl)
   (mux reference 12 14881%num 9772%num 14883%num 14882%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Valid
   (mux reference 13 14883%num 14810%num 14885%num 14884%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Event
   (mux reference 14 14885%num 14872%num 14884%num 14886%num Logic.eq_refl Logic.eq_refl Logic.eq_refl Logic.eq_refl) Machine
   (rv64_cause reference Xlen).
 have Width:size (zext 58 (low 6 (Store.acc 14917%num r)))=64 by rewrite size_zext size_low.
 by rewrite !(low_low _ (leqnn 64)) -Width low_size.
Qed.
End Actual.
Print Assumptions reference_code.
End IMCExceptionReferenceCode.
