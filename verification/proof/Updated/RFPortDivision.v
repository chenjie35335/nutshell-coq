From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import RFPortReference RFPortIMC RFPortJoint
 RFPortDivUnsignedWord RFPortSignedDIV RFPortSignedREM RFPortSignedWord.

Module RFDivision.
Import ReferenceLayout.
(* A single bank invariant accepts each verified arithmetic family.
   This does not discharge decode, operands or pipeline scheduling. *)
Definition signed_div_rules := RFJoint.union RFDivideUnsignedWord.rules RFSignedDIV.accepts.
Lemma signed_div_verified : RFJoint.proved signed_div_rules.
Proof.
 exact (RFJoint.combine _ _ RFDivideUnsignedWord.verified RFSignedDIV.checked).
Qed.
Definition full_width_rules := RFJoint.union signed_div_rules RFSignedREM.accepts.
Lemma full_width_verified : RFJoint.proved full_width_rules.
Proof. exact (RFJoint.combine _ _ signed_div_verified RFSignedREM.checked). Qed.
Definition rules := RFJoint.union full_width_rules RFSignedWord.accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ full_width_verified RFSignedWord.checked). Qed.
Definition supported choices inputs result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices inputs result.
Theorem generated_nonzero_gprs choices inputs result :
 generated_lo_run choices inputs = Some result ->
 supported choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (RFJointAssertions.all_registers rules verified choices inputs result). Qed.
Print Assumptions generated_nonzero_gprs.
End RFDivision.
