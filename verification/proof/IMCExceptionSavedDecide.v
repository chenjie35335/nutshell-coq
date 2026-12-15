From Coq Require Import List ZArith Lia.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths.
From NutProof Require MemoryCanonicalAddress39.
From NutProof Require IMCExceptionSavedTrapJoined.
Module IMCExceptionSavedDecide.
Import ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionSavedTrapJoined.IMCExceptionSavedTrapJoined.
Import IMCExceptionOwnerDecision.IMCExceptionOwnerDecision.
Import IMCExceptionSystemWinners.IMCExceptionSystemWinners.
Import IMCExceptionReferenceOriginWinning.IMCExceptionReferenceOriginWinning.
Local Opaque Store.acc.
Definition decide (P:Prop) := P \/ ~P.
Lemma both (P Q:Prop) : decide P -> decide Q -> decide (P /\ Q).
Proof. unfold decide. tauto. Qed.
Lemma bounded (P:nat->Prop) :
 (forall k,decide(P k))->forall i n,decide(forall k,i<k -> k<n -> P k).
Proof.
 move=>D i n. induction n as [|n IH].
 - left. move=>k _ Impossible. by discriminate Impossible.
 - destruct IH as [Smaller|Fail].
   + have New:decide(i<n -> P n).
     { destruct(D n)as[Hit|Miss];first by left.
       case:(boolP (i<n))=>[Later|Early].
       - right. move=>All. exact(Miss (All (erefl true))).
       - left. move=>Bad. discriminate Bad. }
     destruct New as [Good|Bad].
     * left. move=>k Later Bound. move/ltP:Bound=>Bound.
       destruct(Nat.eq_dec k n)as[Equal|Different].
       -- subst k. exact(Good Later).
       -- apply(Smaller k Later). apply/ltP. lia.
     * right. move=>All. apply Bad. move=>Later. exact(All n Later (ltnSn n)).
   + right. move=>All. apply Fail. move=>k Later Bound.
     apply(All k Later). apply/ltP. move/ltP:Bound=>Bound. lia.
Qed.
Lemma priority {choices} (ex:point choices) i :
 decide(dut_selected(actual choices ex)i).
Proof.
 unfold dut_selected. apply both;first exact(split_eq _ _ _).
 apply bounded. move=>k. exact(split_eq _ _ _).
Qed.
Theorem select {choices} (ex after:point choices) op :
 IMCExceptionSavedTrapJoined.IMCExceptionSavedTrapJoined.fields choices ex after op \/ ~ IMCExceptionSavedTrapJoined.IMCExceptionSavedTrapJoined.fields choices ex after op.
Proof.
 change(decide(IMCExceptionSavedTrapJoined.IMCExceptionSavedTrapJoined.fields choices ex after op)).
 unfold IMCExceptionSavedTrapJoined.IMCExceptionSavedTrapJoined.fields. apply both;first exact(priority ex _).
 unfold IMCExceptionFaultAddressPair.IMCExceptionFaultAddressPair.address_format.
 destruct (IMCExceptionWinnerRows.IMCExceptionWinnerRows.kind op);try by left.
 all: unfold MemoryCanonicalAddress39.MemoryCanonicalAddress39.canonical;
   apply both;exact(split_eq _ _ _).
Qed.
Theorem select_for full {choices} (ex after:point choices) op :
 fields_for choices full ex after op \/ ~fields_for choices full ex after op.
Proof. case:full;[exact(select ex after op)|exact(priority ex _)]. Qed.
End IMCExceptionSavedDecide.
