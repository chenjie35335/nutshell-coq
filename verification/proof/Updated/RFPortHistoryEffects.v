From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutProof Require Import UpdatedNutCoreModel.
From NutUpdated Require Import RFPortReference RFPortIMC RFPortJoint RFPortObservation
 RFPortComputeEffects RFPortCLUIEffect RFPortCSRInitialized RFPortCSRInstruction
 RFPortLoadEffects RFPortLoadHistoryOwner RFPortLoadHistoryRefine.
Module RFHistoryEffects.
Import ReferenceLayout.
Definition base := RFJoint.union RFComputeEffects.rules RFCLUI.accepts.
Lemma base_verified : RFJoint.proved base.
Proof. exact (RFJoint.combine _ _ RFComputeEffects.verified RFCLUI.checked). Qed.
Definition earlier_loads := RFJoint.union base RFLoadHistory.accepts.
Definition actual_loads := RFJoint.union base RFLoads.accepts.
Definition rules := RFCSRInitialized.weak earlier_loads.
Definition checked_rules := RFCSRInitialized.full actual_loads.
Lemma verified : RFJoint.proved checked_rules.
Proof.
 exact (RFJoint.combine _ _ (RFJoint.combine _ _ base_verified RFLoads.checked)
   RFCSRInstruction.checked).
Qed.
Lemma loads choices initial xs states e s prev past :
 RFObservation.logged choices initial xs states (s::prev::past) ->
 RFCSRInitialized.full earlier_loads e s prev past -> checked_rules e s prev past.
Proof.
 move=>Log [[Compute|Load]|CSR].
 - left. by left.
 - left. right. exact (RFLoadHistory.checked _ _ _ _ _ _ _ _ Log Load).
 - by right.
Qed.
Lemma refine e choices inputs result :
 RFJoint.obligation rules e choices inputs result ->
 RFJoint.obligation checked_rules e choices inputs result.
Proof.
 move=>Rule.
 exact (RFLoadRefine.refine_controls _ _ loads e choices inputs result
   (RFCSRInitialized.refine_controls earlier_loads e choices inputs result Rule)).
Qed.
Definition supported choices inputs result :=
 forall e, List.In e lanes -> RFJoint.obligation rules e choices inputs result.
Theorem generated_nonzero_gprs choices inputs result :
 generated_lo_run choices inputs=Some result ->
 supported choices inputs result -> RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=>Run Events.
 apply (RFJointAssertions.all_registers checked_rules verified choices inputs result Run).
 move=>e Member. exact (refine e choices inputs result (Events e Member)).
Qed.
Print Assumptions generated_nonzero_gprs.
End RFHistoryEffects.
