From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import RFPortReference RFPortIMC RFPortJoint
 RFPortRegisterEffects RFPortLoadEffects.
Module RFAllEffects.
Import ReferenceLayout.
(* This combines proved local writeback effects.  It does not assume that
   execution histories satisfy the family protocols without proving them. *)
Definition rules := RFJoint.union RFRegisterEffects.rules RFLoads.accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFRegisterEffects.verified RFLoads.checked). Qed.
Definition supported choices inputs result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices inputs result.
Theorem generated_nonzero_gprs choices inputs result :
 generated_lo_run choices inputs = Some result ->
 supported choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (RFJointAssertions.all_registers rules verified choices inputs result). Qed.
Print Assumptions generated_nonzero_gprs.
End RFAllEffects.
