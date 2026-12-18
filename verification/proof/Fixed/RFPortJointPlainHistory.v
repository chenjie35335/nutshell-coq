From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointActive
 RFPortJointMode RFPortJointStrict RFPortJointHistory RFPortJointLoadCW
 RFPortJointWindow RFPortJointDispatch RFPortJointOldState CSRPortStrictWindow.
Module RFJointPlainHistory.
Definition requests:=RFJointOldState.guarded
 (RFJointOldState.requests RFJointHistory.arithmetic RFJointLoadCW.loads)
 RFJointHistory.effects.
Theorem previous choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 CSRPortStrictWindow.CSRPortStrictWindow.source choices inputs ->
 RFJointOldState.anchors choices inputs RFJointHistory.effects.
Proof.
 move=> Run Along Ledger start xs i0 i1 rest older s0 s1 stores Init Full Exec Ev Ew Log Prior.
 exact (CSRPortStrictWindow.CSRPortStrictWindow.live RFJointHistory.effects
   choices inputs result start xs i0 i1 rest older s0 s1 stores Run Along
   RFJointHistory.valid Ledger Init Full Exec Ev Ew Log Prior).
Qed.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 CSRPortStrictWindow.CSRPortStrictWindow.source choices inputs ->
 RFJointActive.supported requests choices inputs result ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Along Ledger Requests.
 have A:=previous _ _ _ Run Along Ledger.
 have Policy:=RFJointOldState.refine_old choices inputs RFJointHistory.arithmetic
                RFJointLoadCW.loads RFJointHistory.effects A.
 exact (RFJointHistory.strict _ _ _ Run
   (RFJointWindow.supported _ _ _ _ Policy result Requests)).
Qed.
(* One destination protocol per retirement. Other lanes are proved
   idle by the exact register-index selection circuits. *)
Theorem dispatched choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 CSRPortStrictWindow.CSRPortStrictWindow.source choices inputs ->
 RFJointDispatch.single choices inputs requests ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Along Ledger Control.
 exact (generated _ _ _ Run Along Ledger (RFJointDispatch.supported _ _ _ Control result)).
Qed.
Print Assumptions dispatched.
Print Assumptions previous.
Print Assumptions generated.
End RFJointPlainHistory.
