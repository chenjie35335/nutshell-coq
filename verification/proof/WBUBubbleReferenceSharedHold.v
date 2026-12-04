From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require Import ActualFlatEdgeView ActualRegisterLane
 GeneralCommitObservation ReferenceRFSharedInvalidHold.
Module WBUBubbleReferenceSharedHold.
Module V := ActualFlatEdgeView.ActualFlatEdgeView.
Module L := ActualRegisterLane.ActualRegisterLane.
Module M := ReferenceRFSharedMetadata.ReferenceRFSharedMetadata.

(* The checker valid is delayed by one cycle. A WB bubble in v0 causes
   reference storage to hold from v1 to v2, provided reference reset is off.
   This covers x1..31; PC/CSR/memory hold require separate contracts. *)
Theorem wbu_bubble_reference_all_rf_hold choices p0 p1 p2 older i0 s0 i1 s1 i2 s2
 (v0:V.edge_view choices p0 older i0 s0)
 (v1:V.edge_view choices p1 s0 i1 s1)
 (v2:V.edge_view choices p2 s1 i2 s2) :
 is_zero (Store.acc (7922%num) (L.lane_store v0)) = true ->
 Store.acc (7921%num) (L.lane_store v0) = [::false] ->
 is_zero (Store.acc (8902%num) (L.lane_store v1)) = true ->
 List.Forall (fun p =>
   Store.acc (M.current_register p) (L.lane_store v2) =
   Store.acc (M.current_register p) (L.lane_store v1)) M.lanes.
Proof.
 move=> DUTReset Bubble ReferenceReset.
 have Invalid := reference_valid_two_views_boolean choices p0 p1 older
   i0 s0 i1 s1 false v0 v1 DUTReset Bubble.
 apply List.Forall_forall. move=> p Member.
 exact (ReferenceRFSharedInvalidHold.ReferenceRFSharedInvalidHold.lane_invalid_three_views
   p choices p0 p1 p2 older i0 s0 i1 s1 i2 s2 v0 v1 v2 Member Invalid ReferenceReset).
Qed.
Print Assumptions wbu_bubble_reference_all_rf_hold.
End WBUBubbleReferenceSharedHold.
