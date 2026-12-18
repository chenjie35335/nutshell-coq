From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortIMC RFPortJoint RFPortJointHistory
 RFPortJointPlainHistory RFPortJointCovered RFPortJointVisiblePrior RFPortJointLoadCW RFPortJointDispatch RFPortJointCSROwner
 RFPortJointLoadPolicy RFPortJointLoadDispatch CSRPortStrictWindow CSRPortAllPrior.
Module RFJointIntegrated.
Definition requests:=RFJointCovered.requests RFJointHistory.arithmetic
 RFJointLoadDispatch.request RFJointHistory.effects.
Theorem generated choices inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 CSRPortStrictWindow.CSRPortStrictWindow.source choices inputs ->
 RFJointCSROwner.owners choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices RFJointHistory.effects inputs ->
 RFJointDispatch.single choices inputs requests ->
 RFIMC.nonzero_gprs choices inputs result.
Proof.
 move=> Run Along Source Owners All Ledger.
 have Load:=RFJointLoadPolicy.reduce RFJointHistory.arithmetic RFJointCovered.csr
     RFJointHistory.effects choices inputs result Run Ledger.
 have Rest:=RFJointCovered.reduce RFJointHistory.arithmetic RFJointLoadCW.loads
     RFJointHistory.effects choices inputs result Run Owners All Load.
 have Prior:=RFJointVisiblePrior.reduce RFJointHistory.arithmetic RFJointLoadCW.loads
     RFJointHistory.effects choices inputs result Run Owners All Rest.
 exact (RFJointPlainHistory.dispatched choices inputs result Run Along Source Prior).
Qed.
Print Assumptions generated.
End RFJointIntegrated.
