From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit.
From NutProof Require DUTInstructionAccessFault CSRExceptionCaptureFields.
From NutProof Require IMCExceptionSystemOwner IMCExceptionSystemBreakPage IMCExceptionFaultOwnerCommit.
Module IMCExceptionBreakMask.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import ParameterizedRFTransitionCone.ParameterizedRFTransitionCone.
Import IMCExceptionSystemBreakPage.IMCExceptionSystemBreakPage.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Local Opaque Store.acc TE.vtyp.

Section Route.
Import IMCExceptionSystemOwner.IMCExceptionSystemOwner.
Context {choices p q prev inputs states old current next}
 (capture:edge_view choices p prev inputs states)
 (ex:edge_view choices q old current next).
Local Notation s := (lane_store capture).
Local Notation d := (lane_store ex).
Theorem access_link :
 field_link s d 14 7664%num -> Store.acc 41530%num d=Store.acc 48497%num s.
Proof.
 move=> Link. unfold field_link in Link.
 rewrite (lane_reference_connection ex 41530%num 8001%num 1 (statement 6 Logic.eq_refl)
           (field_type ex 41530%num 1 Logic.eq_refl))
         (lane_reference_connection ex 8001%num 7664%num 1 (statement 7 Logic.eq_refl)
           (field_type ex 8001%num 1 Logic.eq_refl)) Link
         (CSRExceptionCaptureFields.CSRExceptionCaptureFields.actual_inputs capture 14 Logic.eq_refl).
 change (LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1) (LoCircuit.LoCircuit.fit (Fuint 1)
   (LoCircuit.LoCircuit.fit (Fuint 1) (Store.acc 48497%num s))))=Store.acc 48497%num s).
 rewrite !fit_idempotent. apply fit_at_width.
 by rewrite (DUTInstructionAccessFault.DUTInstructionAccessFault.access_fault_characterization capture).
Qed.
End Route.
Section Packet.
Import IMCExceptionSystemOwner.IMCExceptionSystemOwner.
Context {choices phase previous inputs states p0 p1 p2 prev i0 s0 i1 s1 i2 s2}
 (capture:edge_view choices phase previous inputs states)
 (ex:edge_view choices p0 prev i0 s0)
 (wb:edge_view choices p1 s0 i1 s1)
 (obs:edge_view choices p2 s1 i2 s2).
Local Notation s := (lane_store capture).
Local Notation d := (lane_store ex).
Local Notation r := (lane_store obs).
Hypothesis Word:Store.acc 7678%num d=LoCircuit.LoCircuit.fit (Fuint 64) (Store.acc 3388%num s).
Hypothesis Operand:Store.acc 3348%num s=[::true] ->Store.acc 43683%num d=low 12 (Store.acc 3333%num s).
Hypothesis BP:field_link s d 12 7660%num.
Hypothesis Access:field_link s d 14 7664%num.
Hypothesis Valid:is_zero(Store.acc 9772%num r)=false.

(* Physical lower word, no selected reference cause is assumed. *)
Theorem ordinary_clear :
 low 32(Store.acc 9773%num r)=from_N 32 1048691 ->
 is_zero(Store.acc 43250%num d)=false -> is_zero(Store.acc 41530%num d)=true.
Proof.
 move=>Ordinary Won.
 have Commit:Store.acc 9772%num r=[::true].
 { have V:=Valid. rewrite (commit_slot ex wb obs) in V |- *. exact(valid_bit _ V). }
 have [_ [_ [EXWord [Event Input]]]]:=committed_instruction ex wb obs Commit.
 have Match:low 32(Store.acc 3388%num s)=from_N 32 1048691.
 { rewrite Input Event EXWord Word fit_uint_low !(low_low _ (leqnn 32))
      !(low_low _ (Logic.eq_refl true:32<=64)) in Ordinary. exact Ordinary. }
 have [_ [_ Clear]]:=ordinary_gates capture ex Match Operand BP Won.
 by rewrite (access_link capture ex Access).
Qed.

(* Quantifying the trigger predicate makes the implication independent
   of all nine other rows. The only property used is the encoding of the
   ordinary EBREAK row, distinct from C.EBREAK for every upper halfword. *)
Theorem priority_exact (trigger:instruction->Prop) :
 (trigger EBREAK -> low 32(Store.acc 9773%num r)=from_N 32 1048691) ->
 (is_zero(Store.acc 41530%num d)=false -> exists i,trigger i) ->
 ((is_zero(Store.acc 41530%num d)=false -> forall i,trigger i ->
    i=EBREAK /\ (is_zero(Store.acc 43311%num d)=false \/ is_zero(Store.acc 41528%num d)=false))
  <-> is_zero(Store.acc 41530%num d)=true).
Proof.
 move=>Encoding Covered. split.
 - move=>Priority. case High:(is_zero(Store.acc 41530%num d));first reflexivity.
   have [i Selected]:=Covered High.
   have [Same On]:=Priority High i Selected. subst i.
   have Won:is_zero(Store.acc 43250%num d)=false.
   { rewrite (IMCExceptionSystemVector.IMCExceptionSystemVector.guard3 ex)
      /IMCExceptionSystemVector.IMCExceptionSystemVector.high.
     destruct On as [Internal|Payload].
     - by rewrite Internal.
     - by rewrite Payload orbT. }
   have Clear:=ordinary_clear (Encoding Selected) Won. by rewrite High in Clear.
 - move=>Clear High. by rewrite Clear in High.
Qed.
End Packet.
End IMCExceptionBreakMask.
