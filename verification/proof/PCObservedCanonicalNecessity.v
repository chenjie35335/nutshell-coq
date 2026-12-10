From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMWeakPCFrontier CommitPCContract PCWidthObservation.
Module PCObservedCanonicalNecessity.
Module W:=IMWeakPCFrontier.IMWeakPCFrontier.
Module PC:=CommitPCContract.CommitPCContract.
Module Width:=PCWidthObservation.PCWidthObservation.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
(* This is the necessity direction of the original full-width PC comparison.
   It adds no execution premise and does not assert low-PC consistency. *)
Theorem comparison_requires_canonical choices p0 p1 older i0 s0 i1 s1
 (before:V.edge_view choices p0 older i0 s0)(after:V.edge_view choices p1 s0 i1 s1):
 low 64(Store.acc 8601%num(A.lane_store after))=low 64(Store.acc 14718%num(A.lane_store after)) ->
 W.canonical39(Store.acc 14718%num(A.lane_store after)).
Proof.
 move=>Same. apply(proj1(W.canonical_low64 _ _ Same)).
 rewrite(PC.checker_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after).
 exact(W.canonical_extension _(Width.wb_pc_input_width choices p0 older i0 s0 before)).
Qed.
Print Assumptions comparison_requires_canonical.
End PCObservedCanonicalNecessity.
