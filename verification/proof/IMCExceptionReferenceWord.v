From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ReferenceBitwiseGuardExclusion ReferenceMemoryInstructionView.
From NutProof Require IMCExceptionFaultRows.
From NutProof Require ReferenceEventLocalEffects.

Module IMCExceptionReferenceWord.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ReferenceBitwiseGuardExclusion.ReferenceBitwiseGuardExclusion.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Local Opaque TE.vtyp Store.acc.

(* Neither replacement instruction of the reference normalization mux can
   satisfy any of the ten ordinary fault-row masks. *)
Lemma reject_replacements i :
 andB (low 32 (from_nat 32 0)) (mask32 (selected i)) <> literal32 (selected i) /\
 andB (low 32 (from_nat 32 19)) (mask32 (selected i)) <> literal32 (selected i).
Proof. destruct i; vm_compute; split; discriminate. Qed.

Section Actual.
Context {choices phase previous inputs states}
 (view:edge_view choices phase previous inputs states).
Local Notation wires := (lane_store view).
Theorem selected_raw i :
 is_zero (Store.acc (key i) wires)=false ->
 is_zero (Store.acc 9772%num wires)=false /\
 is_zero (Store.acc 41233%num wires)=false /\
 Store.acc 14936%num wires=low 32 (Store.acc 9773%num wires).
Proof.
 move=>Active.
 have Pattern:=selected_pattern (selected i) view (selected_member i) Active.
 have [NoIdle NoBlocked]:=reject_replacements i.
 have Shape:=ReferenceMemoryInstructionView.ReferenceMemoryInstructionView.instruction_shape view.
 case Valid:(is_zero (Store.acc 9772%num wires)) in Shape |- *.
 - rewrite Shape in Pattern. exact (False_rect _ (NoIdle Pattern)).
 case Pass:(is_zero (Store.acc 41233%num wires)) in Shape |- *.
 - rewrite Shape in Pattern. exact (False_rect _ (NoBlocked Pattern)).
 exact (conj Logic.eq_refl (conj Logic.eq_refl Shape)).
Qed.

Theorem reference_word i :
 is_zero (Store.acc (key i) wires)=false ->
 is_zero (Store.acc 14810%num wires)=false ->
 Store.acc 8906%num wires=zext 32 (low 32 (Store.acc 9773%num wires)).
Proof.
 move=>Active Event.
 have [Valid [_ Raw]]:=selected_raw i Active.
 have Enabled:ReferenceEventLocalEffects.ReferenceEventLocalEffects.active view=true
   by rewrite /ReferenceEventLocalEffects.ReferenceEventLocalEffects.active Valid Event.
 rewrite (ReferenceEventLocalEffects.ReferenceEventLocalEffects.actual_exception_instruction view)
    Enabled Raw -(@low_as_extract 32 _ Logic.eq_refl) (low_low _ (leqnn 32)).
 apply fit_at_width. by rewrite size_zext size_low.
Qed.

(* Ownership and upper-half representation are local observations of the
   DUT event payload, independent of assumptions on frontend words. *)
Theorem word_agreement i :
 is_zero (Store.acc (key i) wires)=false ->
 is_zero (Store.acc 14810%num wires)=false ->
 Store.acc 9773%num wires=low 32 (Store.acc 8454%num wires) ->
 Store.acc 8454%num wires=zext 32 (low 32 (Store.acc 8454%num wires)) ->
 Store.acc 8906%num wires=Store.acc 8454%num wires.
Proof.
 move=>Selected Event Owner Extended.
 rewrite (reference_word i Selected Event) Owner (low_low _ (leqnn 32)).
 exact (Logic.eq_sym Extended).
Qed.
End Actual.
Print Assumptions selected_raw.
Print Assumptions reference_word.
Print Assumptions word_agreement.
End IMCExceptionReferenceWord.
