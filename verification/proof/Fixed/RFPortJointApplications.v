From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortJoint RFPortJointDispatch RFPortJointLoadCW
 RFPortJointLoadPolicy RFPortJointLoadDispatch RFPortJointLoadIdle RFPortJointIdleHistory.
From NutFixed Require Import RFPortJointOldState RFPortJointVisiblePrior RFPortJointCovered
 RFPortJointInterior RFPortJointCSROwner CSRPortAllPrior.
Module RFJointApplications.
Local Opaque lo_module_0_stmts.
Definition requests base effects:=RFJointInterior.requests base RFJointLoadIdle.load effects.
Theorem reduce base effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJointCSROwner.owners choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 RFJointDispatch.single choices inputs (requests base effects) ->
 RFJointDispatch.single choices inputs (RFJointOldState.guarded
   (RFJointOldState.requests base RFJointLoadCW.loads) effects).
Proof.
 move=> Run Along Owners All Ledger.
 have Response:=RFJointIdleHistory.requests base RFJointInterior.csr effects choices inputs Along Ledger.
 have Load:=RFJointLoadPolicy.reduce base RFJointInterior.csr effects choices inputs result Run Response.
 have Common:=RFJointInterior.reduce base RFJointLoadCW.loads effects choices inputs result Run Owners All Load.
 have Rest:=RFJointCovered.reduce base RFJointLoadCW.loads effects choices inputs result Run Owners All Common.
 exact (RFJointVisiblePrior.reduce base RFJointLoadCW.loads effects choices inputs result Run Owners All Rest).
Qed.
Print Assumptions reduce.
End RFJointApplications.
