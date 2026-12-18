From Coq Require Import List.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From NutFixed Require Import FixedNutCoreModel RFPortJoint RFPortJointOldState.
From NutFixed Require Import CSRPortLedger CSRPortLedgerWindow CSRPortAllPrior.
Module RFJointCohort.
Local Opaque lo_module_0_stmts.
Definition source choices effects inputs :=
 CSRPortLedgerWindow.CSRPortLedgerWindow.source choices inputs /\
 CSRPortLedger.CSRPortLedger.sources choices effects inputs.
Theorem previous choices effects inputs result :
 generated_lo_run choices inputs=Some result ->
 lo_assumptions_along choices inputs ->
 RFJoint.proved effects ->
 source choices effects inputs ->
 RFJointOldState.anchors choices inputs effects /\
 CSRPortAllPrior.CSRPortAllPrior.rules choices effects inputs.
Proof.
 move=> Run Along Valid [Plain Ledger].
 have [Modes Rules]:=CSRPortLedger.CSRPortLedger.close choices effects inputs result Run Ledger.
 split;last exact Rules.
 move=> start xs i0 i1 rest older s0 s1 stores Init Full Exec Ev Ew Log Prior.
 exact (CSRPortLedgerWindow.CSRPortLedgerWindow.live effects choices inputs result
    start xs i0 i1 rest older s0 s1 stores Run Along Valid Modes Plain Init Full Exec Ev Ew Log Prior).
Qed.
Print Assumptions previous.
End RFJointCohort.
