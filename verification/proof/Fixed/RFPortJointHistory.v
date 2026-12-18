From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortIntegerEffects
 RFPortJointCycle RFPortJointMode RFPortJointActive RFPortJointStrict RFPortJointDynamic RFPortJointWide RFPortJointInteger
 RFPortJointLoadCW RFPortLoadEffects RFPortJointCSR RFPortJointImmediateOps RFPortJointUpperOps.
Module RFJointHistory.
Local Opaque lo_module_0_stmts.
(* A single older-prefix induction, allowing a dependency to cross
   instruction families. None of the incoming arithmetic or load rules
   compares an operand pair. CSR reads use per-bit visible source coherence. *)
Definition arithmetic:=RFJoint.union RFJointInteger.requests
 (RFJoint.union RFJointUpperOps.accepts RFJointImmediateOps.accepts).
Definition requests:=RFJoint.union arithmetic
 (RFJoint.union RFJointLoadCW.loads RFJointCSR.accepts).
Definition effects:=RFJoint.union RFJointImmediateOps.rules
 (RFJoint.union RFLoads.accepts RFJointCSR.accepts).
Theorem valid:RFJoint.proved effects.
Proof. exact (RFJoint.combine _ _ RFJointImmediateOps.valid (RFJoint.combine _ _ RFLoads.checked RFJointCSR.checked)). Qed.
Lemma integer:RFJointDynamic.realizes RFJointInteger.requests RFJointImmediateOps.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e H.
 left. exact (RFJointInteger.policy _ Valid _ _ _ _ _ _ _ _ Init Log Earlier e H).
Qed.
Lemma upper:RFJointDynamic.realizes RFJointUpperOps.accepts RFJointImmediateOps.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e H.
 left. left. exact (RFJointUpperOps.policy _ Valid _ _ _ _ _ _ _ _ Init Log Earlier e H).
Qed.
Lemma csr:RFJointDynamic.realizes RFJointCSR.accepts RFJointCSR.accepts.
Proof. by move=> old Valid choices init start xs final u w past Init Log Earlier e H. Qed.
Theorem policy:RFJointDynamic.realizes requests effects.
Proof.
 exact (RFJointDynamic.join _ _ _ _ (RFJointDynamic.combine _ _ _ integer (RFJointDynamic.combine _ _ _ upper RFJointImmediateOps.policy))
    (RFJointDynamic.join _ _ _ _ RFJointLoadCW.policy csr)).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointCycle.supported requests choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (RFJointDynamic.generated _ _ valid policy choices inputs result). Qed.
(* The first sample has no previous write. All later modes follow from
   cycle-zero reset and preservation of the physical MISA register. *)
Theorem initialized choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointCycle.supported (RFJointMode.guarded requests) choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Req.
 exact (generated _ _ _ Run (RFJointMode.discharge requests _ _ _ Run Req)).
Qed.
(* A concrete commit has a current EX origin two edges earlier. A bubble
   cannot coincide with a preceding architectural writeback. *)
Theorem committed choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointActive.supported (RFJointMode.guarded requests) choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Req.
 exact (initialized _ _ _ Run (RFJointActive.discharge _ _ _ _ Req)).
Qed.
(* Only earlier outgoing controls are available for establishing a CSR
   read. No current writeback fact can be used for that purpose. *)
Definition prior_requests:=RFJointMode.guarded (RFJointStrict.conditional requests effects).
Theorem strict choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointActive.supported prior_requests choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Req.
 exact (RFJointStrict.generated _ _ valid policy _ _ _ Run
   (RFJointMode.discharge _ _ _ _ Run (RFJointActive.discharge _ _ _ _ Req))).
Qed.
Print Assumptions strict.
Print Assumptions committed.
Print Assumptions initialized.
Print Assumptions valid.
Print Assumptions policy.
Print Assumptions generated.
End RFJointHistory.
