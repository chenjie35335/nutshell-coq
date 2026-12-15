From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane EXConsumeCapture
 EXValidTransition EXValidFields EXValidBindings WBUValidTransition WBUControlFields
 WBUControlBindings EffectiveWriteIntent ParameterizedRFTransitionCone
 GeneralCommitObservation ScoreboardWBWriterOrigin.
Module EXWBCheckerTokenStep.



Definition active (s:Store.t) (id:VarOrder.T) := ~~ is_zero (Store.acc id s).
Definition occupied (slot:option nat) : bool :=
 match slot with Some _ => true | None => false end.
Record tokens := Tokens {
 ex_token : option nat;
 wb_token : option nat;
 checker_token : option nat
}.
Definition slot_validity (s:Store.t) (t:tokens) : Prop :=
 occupied (ex_token t) = active s (8009%num) /\
 occupied (wb_token t) = active s (7921%num) /\
 occupied (checker_token t) = active s (9772%num).

(* k is the issue-capture cycle number supplied by the later real-history
   induction. This local lemma does not assert freshness of arbitrary k.
   Flush/reset cancel slots; checker carries the OLD WB independently of
   the current EX/WB flush, exactly as the delayed commit register does. *)
Definition advance_tokens (k:nat) (s:Store.t) (t:tokens) : tokens :=
 Tokens
  (if is_zero (Store.acc (1297%num) s) then
    if is_zero (Store.acc (8381%num) s) then
     if is_zero (Store.acc (8324%num) s) then
      if is_zero (Store.acc (8256%num) s) then ex_token t else None
     else Some k
    else None
   else None)
  (if is_zero (Store.acc (1297%num) s) &&
      is_zero (Store.acc (8320%num) s) &&
      ~~ is_zero (Store.acc (8256%num) s)
   then ex_token t else None)
  (if is_zero (Store.acc (7922%num) s) then wb_token t else None).

(* The boolean premise needed by GeneralCommitObservation is derived from
   the actual fitted WB-valid connection, not required from a caller. *)
Lemma wb_valid_boolean {choices phase previous inputs states}
 (view:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices phase previous inputs states) :
 Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
 [::active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) (7921%num)].
Proof.
 have Observed : Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7568%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)).
 { apply WBUControlFields.WBUControlFields.control_reference;
   [cbn [WBUControlBindings.WBUControlBindings.control_equation_statements List.In]; tauto |
    cbn [WBUControlBindings.WBUControlBindings.control_frontier List.In]; tauto]. }
 have Width : size (Store.acc (7921%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store view)) = 1.
 { by rewrite Observed ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.fit_uint_low size_low. }
 have [bit Bit] := EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 unfold active. rewrite Bit. by destruct bit.
Qed.
Lemma checker_valid_event choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) (9772%num) =
 (if is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))
  then active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) (7921%num) else false).
Proof.
 case Reset: (is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
 - have Next := GeneralCommitObservation.reference_valid_two_views_boolean
     choices p0 p1 older i0 s0 i1 s1 (active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) (7921%num))
     v0 v1 Reset (wb_valid_boolean v0).
   unfold active at 1. rewrite Next.
   by case: (active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) (7921%num)).
 - have Next := GeneralCommitObservation.reference_valid_two_views_reset
     choices p0 p1 older i0 s0 i1 s1 v0 v1 Reset.
   by unfold active at 1; rewrite Next.
Qed.

Lemma ex_valid_event choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) (8009%num) =
 (if is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) then
   if is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) then
    if is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) then
     if is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) then
      active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) (8009%num) else false
    else true
   else false
  else false).
Proof.
 have Next := EXValidTransition.EXValidTransition.valid_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have Observed : Store.acc (8009%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) =
   firrtl.LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc (7680%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)).
 { apply EXValidFields.EXValidFields.control_reference;
   [cbn [EXValidBindings.EXValidBindings.control_equation_statements List.In]; tauto |
    cbn [EXValidBindings.EXValidBindings.control_frontier List.In]; tauto]. }
 rewrite (EXConsumeCapture.EXConsumeCapture.consume_capture_zero_equal v0) -Observed in Next.
 unfold active at 1. rewrite Next.
 by case: (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
    case: (is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
    case: (is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
    case: (is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Qed.
Lemma wb_valid_event choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) :
 active (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) (7921%num) =
 (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) &&
  is_zero (Store.acc (8320%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)) &&
  ~~ is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Proof.
 have Next := WBUValidTransition.WBUValidTransition.valid_transition_two_views
   choices p0 p1 older i0 s0 i1 s1 v0 v1.
 unfold active. rewrite Next.
 by case: (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
    case: (is_zero (Store.acc (8320%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
    case: (is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))).
Qed.

(* Conditional invariant preservation over TWO successful actual evaluations.
   No abstract Step/handshake premise; initial correspondence remains an
   explicit invariant antecedent for the subsequent execute_samples proof. *)
Theorem advance_preserves_slot_validity choices p0 p1 older i0 s0 i1 s1
 (v0:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)
 (v1:NutProof.ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1) k t :
 slot_validity (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) t ->
 slot_validity (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v1) (advance_tokens k (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0) t).
Proof.
 move=> [EX [WB Checker]].
 have NextEX := ex_valid_event choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have NextWB := wb_valid_event choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have NextChecker := checker_valid_event choices p0 p1 older i0 s0 i1 s1 v0 v1.
 have CaptureLive := ScoreboardWBWriterOrigin.ScoreboardWBWriterOrigin.wb_capture_implies_ex_valid v0.
 unfold slot_validity, advance_tokens; cbn [ex_token wb_token checker_token].
 rewrite NextEX NextWB NextChecker. split.
 - case: (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
   case: (is_zero (Store.acc (8381%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
   case: (is_zero (Store.acc (8324%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0)));
   case: (is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))); cbn; try reflexivity; exact EX.
 - split.
   + case: (is_zero (Store.acc (1297%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))); last reflexivity.
     case: (is_zero (Store.acc (8320%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))); last reflexivity.
     case Capture: (is_zero (Store.acc (8256%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))); first reflexivity.
     cbn. rewrite EX. unfold active. by rewrite (CaptureLive Capture).
   + case: (is_zero (Store.acc (7922%num) (NutProof.ActualRegisterLane.ActualRegisterLane.lane_store v0))); cbn; [exact WB | reflexivity].
Qed.
Print Assumptions wb_valid_boolean.
Print Assumptions checker_valid_event.
Print Assumptions advance_preserves_slot_validity.
End EXWBCheckerTokenStep.
