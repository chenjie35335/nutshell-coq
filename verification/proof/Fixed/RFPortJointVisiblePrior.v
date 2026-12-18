From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortJoint RFPortJointVisible RFPortJointCSROwner
 RFPortJointPlainRequest RFPortJointDispatch RFPortJointOldState CSRPortAllPrior CSRPortUniform.
Module RFJointVisiblePrior.
Local Opaque lo_module_0_stmts.
Theorem previous choices effects inputs result :
 generated_lo_run choices inputs=Some result ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 RFJointVisible.anchors choices inputs effects.
Proof.
 move=> Run All r.
 exact (fun start xs i0 i1 rest older s0 s1 stores =>
   CSRPortAllPrior.CSRPortAllPrior.live choices effects inputs result
    (CSRPortUniform.CSRPortUniform.row r) start xs i0 i1 rest older s0 s1 stores Run All).
Qed.
Theorem reduce base loads effects choices inputs result :
 generated_lo_run choices inputs=Some result ->
 RFJointCSROwner.owners choices inputs ->
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs ->
 RFJointDispatch.single choices inputs (RFJointVisible.requests base loads effects) ->
 RFJointDispatch.single choices inputs (RFJointOldState.guarded (RFJointOldState.requests base loads) effects).
Proof.
 move=> Run Owners All Ledger.
 have Prior:=previous _ _ _ _ Run All.
 exact (RFJointPlainRequest.reduce _ _ _ _ _ _ Run
    (RFJointVisible.reduce _ _ _ _ _ _ Run Owners Prior Ledger)).
Qed.
Print Assumptions reduce.
End RFJointVisiblePrior.
