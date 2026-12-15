From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require IMWeakPCFrontier CommitPCContract PCWidthObservation.
Module PCObservedCanonicalNecessity.





(* This is the necessity direction of the original full-width PC comparison.
   It adds no execution premise and does not assert low-PC consistency. *)
Theorem comparison_requires_canonical choices p0 p1 older i0 s0 i1 s1
 (before:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p0 older i0 s0)(after:ActualFlatEdgeView.ActualFlatEdgeView.edge_view choices p1 s0 i1 s1):
 low 64(Store.acc 8601%num(ActualRegisterLane.ActualRegisterLane.lane_store after))=low 64(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store after)) ->
 IMWeakPCFrontier.IMWeakPCFrontier.canonical39(Store.acc 14718%num(ActualRegisterLane.ActualRegisterLane.lane_store after)).
Proof.
 move=>Same. apply(proj1(IMWeakPCFrontier.IMWeakPCFrontier.canonical_low64 _ _ Same)).
 rewrite(CommitPCContract.CommitPCContract.checker_pc_two_views choices p0 p1 older i0 s0 i1 s1 before after).
 exact(IMWeakPCFrontier.IMWeakPCFrontier.canonical_extension _(PCWidthObservation.PCWidthObservation.wb_pc_input_width choices p0 older i0 s0 before)).
Qed.
Print Assumptions comparison_requires_canonical.
End PCObservedCanonicalNecessity.
