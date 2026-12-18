From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import RFPortReference RFPortIMC RFPortJoint
 RFPortComputeEffects RFPortLoadEffects RFPortCLUIEffect RFPortCSRInitialized RFPortCSRInstruction.
Module RFFinalEffects.
Import ReferenceLayout.
Definition compute_loads := RFJoint.union RFComputeEffects.rules RFLoads.accepts.
Lemma compute_loads_verified : RFJoint.proved compute_loads.
Proof. exact (RFJoint.combine _ _ RFComputeEffects.verified RFLoads.checked). Qed.
Definition other := RFJoint.union compute_loads RFCLUI.accepts.
Lemma other_verified : RFJoint.proved other.
Proof. exact (RFJoint.combine _ _ compute_loads_verified RFCLUI.checked). Qed.
(* ID register coherence is derived from initialization, while the other
   source/timing/operand obligations remain explicit in supported. *)
Definition rules := RFCSRInitialized.weak other.
Definition supported choices inputs result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices inputs result.
Theorem generated_nonzero_gprs choices inputs result :
 generated_lo_run choices inputs=Some result ->
 supported choices inputs result -> RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=>Run Events.
 apply (RFJointAssertions.all_registers (RFCSRInitialized.full other)
   (RFJoint.combine _ _ other_verified RFCSRInstruction.checked) choices inputs result Run).
 move=>e Member.
 exact (RFCSRInitialized.refine_controls other e choices inputs result (Events e Member)).
Qed.
Print Assumptions generated_nonzero_gprs.
End RFFinalEffects.
