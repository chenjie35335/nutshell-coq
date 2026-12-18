From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortIntegerEffects
 RFPortJointCycle RFPortJointDynamic RFPortJointCore RFPortJointExtra RFPortJointLink
 RFPortJointI RFPortJointWide RFPortALUWord.
Module RFJointInteger.
Import RFJoint RFJointDynamic.
Definition base:=union RFJointExtra.combined (union RFJointI.accepts RFJointLink.accepts).
Lemma includes:realizes base RFIntegerEffects.rules.
Proof. exact (combine _ _ _ RFJointCore.all (combine _ _ _ RFJointI.verified RFJointLink.verified)). Qed.
Definition requests:=union base RFJointWide.accepts.
Theorem policy:realizes requests RFJointWide.rules.
Proof.
 move=> old Valid choices init start xs final u w past Init Log Earlier e [Int|Word].
 - left. exact (includes _ Valid _ _ _ _ _ _ _ _ Init Log Earlier e Int).
 - exact (RFJointWide.verified _ Valid _ _ _ _ _ _ _ _ Init Log Earlier e Word).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointCycle.supported requests choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof. exact (RFJointDynamic.generated _ _ RFJointWide.checked policy choices inputs result). Qed.
Print Assumptions policy.
Print Assumptions generated.
End RFJointInteger.
