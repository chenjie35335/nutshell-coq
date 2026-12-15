From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require ScoreboardWBWriterOrigin.
From NutProof Require IMCExceptionFaultOwnerCommit IMCExceptionFaultOwnerPayload.
Module IMCExceptionSystemSlot.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionFaultOwnerBindings.IMCExceptionFaultOwnerBindings.
Import IMCExceptionFaultOwnerValid.IMCExceptionFaultOwnerValid.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionFaultOwnerPayload.IMCExceptionFaultOwnerPayload.
Local Opaque TE.vtyp Store.acc.

Section Actual.
Context {choices p0 p1 p2 prev i0 s0 i1 s1 i2 s2}
 (ex:edge_view choices p0 prev i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation d := (lane_store ex).
Local Notation v := (lane_store obs).
Lemma actual_commit :
 is_zero(Store.acc 9772%num v)=false -> Store.acc 9772%num v=[::true].
Proof.
 rewrite (commit_slot ex wb obs).
 case: (is_zero (Store.acc 1297%num (lane_store wb)) &&
   (is_zero (Store.acc 1297%num (lane_store ex)) &&
    is_zero (Store.acc 8320%num (lane_store ex)) &&
    ~~is_zero (Store.acc 8256%num (lane_store ex))));first by move=>_.
 discriminate.
Qed.

(* Commit entails the live EX slot. The reference consumes the low 32 bits
   of its word even when the operation only depends on the low halfword. *)
Theorem slot :
 Store.acc 9772%num v=[::true] ->
 Store.acc 8009%num d=[::true] /\ Store.acc 7951%num d=[::false] /\
 Store.acc 9773%num v=low 32 (Store.acc 7678%num d) /\
 (Store.acc 42680%num d=[::true] -> Store.acc 8462%num v=[::true]).
Proof.
 move=> Commit.
 have [C [_ [Word [Event Input]]]] := committed_instruction ex wb obs Commit.
 have Live := ScoreboardWBWriterOrigin.ScoreboardWBWriterOrigin.wb_capture_implies_ex_valid ex C.
 rewrite (commit_slot ex wb obs) in Commit. injection Commit as Enabled.
 move/andP: Enabled=>[R1 Stage]. move/andP: Stage=>[Front _].
 move/andP: Front=>[R0 Safe].
 split.
 - have V:=bit_value ex 8009%num ltac:(by rewrite
      (lane_reference_connection ex 8009%num 7680%num 1
        (statement 54 Logic.eq_refl) (field_type ex 8009%num 1 Logic.eq_refl)) fit_uint_low size_low).
   by rewrite Live in V.
 split.
 - have F:=bit_value ex 7951%num ltac:(by rewrite
      (lane_reference_connection ex 7951%num 7950%num 1
        (statement 52 Logic.eq_refl) (field_type ex 7951%num 1 Logic.eq_refl)) fit_uint_low size_low).
   rewrite -(flush_alias ex) in Safe. by rewrite Safe in F.
 split.
 - by rewrite Input Event Word (low_low _ (Logic.eq_refl true:32<=64)).
 - move=>Trap. by rewrite (event_valid ex wb obs) R0 R1 Trap.
Qed.
End Actual.
Print Assumptions actual_commit.
Print Assumptions slot.
End IMCExceptionSystemSlot.
