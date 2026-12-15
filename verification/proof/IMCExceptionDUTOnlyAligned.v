From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require FrontendIMCLegalStrictJointRun IMStrictLinkedCheckerWindow DUTLSUIMCLegalIdleStrictRun.
From NutProof Require IMCExceptionDUTOnlyRows IMCExceptionAccessSite IMCExceptionSystemMemoryQuiet IMCExceptionDUTOnly
 IMCExceptionSystemMemoryAligned IMCExceptionCapturedOwner IMCExceptionStatusRun IMCExceptionReferenceCompressedLegal.
Module IMCExceptionDUTOnlyAligned.
Import IMCExceptionDUTOnly.IMCExceptionDUTOnly.
Import ActualFlatEdgeView.ActualFlatEdgeView ActualRegisterLane.ActualRegisterLane.
Import EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Import IMCExceptionCursorLedger.IMCExceptionCursorLedger.
Import IMCExceptionJointIteration.IMCExceptionJointIteration.
Import IMCExceptionFaultRows.IMCExceptionFaultRows.
Import IMCExceptionDUTOnlyRows.IMCExceptionDUTOnlyRows.
Import IMCExceptionSystemMemoryRow.IMCExceptionSystemMemoryRow.
Import IMCExceptionSystemMemoryAligned.IMCExceptionSystemMemoryAligned.
Import IMCExceptionSystemFrontendRun.IMCExceptionSystemFrontendRun.
Import IMCExceptionFaultOwnerCommit.IMCExceptionFaultOwnerCommit.
Import IMCExceptionSystemSlot.IMCExceptionSystemSlot.
Import IMCExceptionAccessSite.IMCExceptionAccessSite.
Import CompressedMemoryDecodeSelection.CompressedMemoryDecodeSelection.
Local Opaque lo_module_0_stmts TE.vtyp Store.acc LoFormalCircuit.LoFormalCircuit.eval_module.

Section Run.
Context (choices:LoFormalExpr.LoFormalExpr.invalid_choices)
 (samples:seq(VarOrder.T*seq bits)) (initial:LoCircuit.LoCircuit.circuit_state).
Let whole:=LoRunPrefixSamples.LoRunPrefixSamples.samples samples.
Let reset_sample:=head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports) whole.
Hypothesis Init:LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial
 1 [::lo_module_0] 0%num [::] [::] reset_sample true=Some initial.
Hypothesis Legal:FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole.
Hypothesis Startup:IMStartupResetExecutionDomain.IMStartupResetExecutionDomain.domain choices initial whole.
Local Notation run := (LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole).
Local Notation step := (edge choices samples initial).

Theorem cases_with_fu ex before after records :
 run ex records -> step ex before -> step before after ->
 invariant choices initial whole before -> wb_event before=true ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 is_zero(Store.acc 14810%num(wires after))=true ->
 access_site ex \/ (Store.acc 7967%num(wires ex)=from_nat 3 1 /\ compressed_misalignment (wires ex) (wires after)).
Proof.
 move=>Run A B Prior. refine(cases_input choices samples initial Init Legal Startup ex before after records Run A B _).
 left. move=>i. exact(IMCExceptionSystemMemoryQuiet.IMCExceptionSystemMemoryQuiet.ordinary_quiet_access
    choices samples initial Init Legal ex before after records i Run A B Prior).
Qed.
Theorem cases ex before after records :
 run ex records -> step ex before -> step before after ->
 invariant choices initial whole before -> wb_event before=true ->
 is_zero(Store.acc 9772%num(wires after))=false ->
 is_zero(Store.acc 14810%num(wires after))=true ->
 access_site ex \/ compressed_misalignment (wires ex) (wires after).
Proof.
 move=>Run E0 E1 Prior WB Valid Quiet.
 have [Access|[_ Mis]]:=cases_with_fu ex before after records Run E0 E1 Prior WB Valid Quiet.
 - by left.
 - by right.
Qed.
End Run.
End IMCExceptionDUTOnlyAligned.
