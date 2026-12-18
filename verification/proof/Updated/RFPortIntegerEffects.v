From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import RFPortReference RFPortIMC RFPortJoint
 RFPortDivision RFPortMulMore.

Module RFIntegerEffects.
Import ReferenceLayout.
(* All thirteen RV64 M arithmetic effects are included in this union.
   Instruction selection, operands and owner timing remain explicit. *)
Definition rules := RFJoint.union RFDivision.rules RFMulMore.accepts.
Lemma verified : RFJoint.proved rules.
Proof. exact (RFJoint.combine _ _ RFDivision.verified RFMulMore.checked). Qed.
Definition supported choices inputs result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices inputs result.
Theorem generated_nonzero_gprs choices inputs result :
 generated_lo_run choices inputs = Some result ->
 supported choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (RFJointAssertions.all_registers rules verified choices inputs result). Qed.
Print Assumptions generated_nonzero_gprs.
End RFIntegerEffects.
