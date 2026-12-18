From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointHistory RFPortJointStructured RFPortJointPCPolicy.
From NutFixed Require Import RFPortJointApplications RFPortJointCSROwner RFPortJointCohort RFPortJointDispatch.
Module RFJointContinuation.
Definition requests:=RFJointApplications.requests RFJointPCPolicy.requests RFJointHistory.effects.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJointCohort.source choices RFJointHistory.effects inputs ->
 RFJointCSROwner.owners choices inputs ->
 RFJointDispatch.single choices inputs requests ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Along Source Owners Ledger.
 have [Plain Prior]:=RFJointCohort.previous _ _ _ _ Run Along RFJointHistory.valid Source.
 have Route:=RFJointApplications.reduce RFJointPCPolicy.requests RFJointHistory.effects
               choices inputs result Run Along Owners Prior Ledger.
 exact (RFJointStructured.generated _ _ _ Run Plain Route).
Qed.
Print Assumptions generated.
End RFJointContinuation.
