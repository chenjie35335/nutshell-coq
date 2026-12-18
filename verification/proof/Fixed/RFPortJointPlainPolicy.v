From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointActive
 RFPortJointMode RFPortJointStrict RFPortJointDynamic RFPortJointCSR
 RFPortJointWindow RFPortJointDispatch RFPortJointOldState.
Module RFJointPlainPolicy.
(* Abstract over instruction families, leaving no abstract semantic equality.
   The concrete witnesses are RFJointHistory.valid and RFJointHistory.policy.
   Their proof closure does not depend on this source transformation. *)
Definition selected base loads :=
 RFJoint.union base (RFJoint.union loads RFJointCSR.accepts).
Definition requests base loads effects:=RFJointOldState.guarded (RFJointOldState.requests base loads) effects.
Theorem generated base loads effects choices inputs result :
 RFJoint.proved effects ->
 RFJointDynamic.realizes (selected base loads) effects ->
 generated_lo_run choices inputs=Some result ->
 RFJointOldState.anchors choices inputs effects ->
 RFJointDispatch.single choices inputs (requests base loads effects) ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Valid Policy Run Anchors Protocol.
 have Transform:=RFJointOldState.refine_old choices inputs base loads effects Anchors.
 have Source:=RFJointDispatch.supported _ _ _ Protocol result.
 have Active:=RFJointWindow.supported _ _ _ _ Transform result Source.
 have Stable:=RFJointActive.discharge _ _ _ _ Active.
 have Prior:=RFJointMode.discharge _ _ _ _ Run Stable.
 exact (RFJointStrict.generated _ _ Valid Policy _ _ _ Run Prior).
Qed.
Print Assumptions generated.
End RFJointPlainPolicy.
