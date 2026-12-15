From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require Import IMCLegalNoExceptionExecutionDomain DUTMTrapCSRZeroStep DUTMTrapCSRBindings IMCLegalNoExceptionTrapClear DUTPMPIMCLegalStrictRun CSRSoftwareWriteBaseZero FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
Module DUTMTrapCSRIMCLegalStrictRun.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall k delay,Store.acc(DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k delay. exact(DUTMTrapCSRZeroStep.DUTMTrapCSRZeroStep.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k delay Init).
 - have Pair:=DUTPMPIMCLegalStrictRun.DUTPMPIMCLegalStrictRun.actual_nonwrite choices reset_sample initial whole Initialize(IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.imc_domain choices initial whole Domain)before records Past.
   have NoWrite:=CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Pair.
   have NoSTrap:=IMCLegalNoExceptionTrapClear.IMCLegalNoExceptionTrapClear.actual_trap_clear choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in IH,NoWrite,NoSTrap|-*.
   move=>k delay.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(DUTMTrapCSRBindings.DUTMTrapCSRBindings.target k delay)64 41545%num(DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_prefix k delay)(DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_suffix k delay)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_split k delay)(DUTMTrapCSRBindings.DUTMTrapCSRBindings.decl_after k delay)(DUTMTrapCSRZeroStep.DUTMTrapCSRZeroStep.pending_frame k delay).
   rewrite Carry. exact(DUTMTrapCSRZeroStep.DUTMTrapCSRZeroStep.next_zero v0 k NoWrite NoSTrap(IH k false)delay).
Qed.
End DUTMTrapCSRIMCLegalStrictRun.
