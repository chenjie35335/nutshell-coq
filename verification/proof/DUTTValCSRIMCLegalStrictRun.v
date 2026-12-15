From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require Import IMCLegalNoExceptionWriterGates IMCLegalNoExceptionExecutionDomain DUTTValCSRZeroStep DUTTValCSRBindings IMCLegalNoExceptionTrapClear DUTPMPIMCLegalStrictRun CSRSoftwareWriteBaseZero FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
Module DUTTValCSRIMCLegalStrictRun.
Local Opaque lo_module_0_stmts LoCircuit.LoCircuit.reg_ids LoCircuit.LoCircuit.type_env TE.vtyp.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall k delay,Store.acc(DUTTValCSRBindings.DUTTValCSRBindings.target k delay)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k delay. exact(DUTTValCSRZeroStep.DUTTValCSRZeroStep.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k delay Init).
 - have Pair:=DUTPMPIMCLegalStrictRun.DUTPMPIMCLegalStrictRun.actual_nonwrite choices reset_sample initial whole Initialize(IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.imc_domain choices initial whole Domain)before records Past.
   have NoWrite:=CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)Pair.
   have NoSTrap:is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true ->
    is_zero(Store.acc 42680%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true /\is_zero(Store.acc 43618%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true /\is_zero(Store.acc 43598%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)))=true.
   { move=>Reset. have Trap:=IMCLegalNoExceptionTrapClear.IMCLegalNoExceptionTrapClear.actual_trap_clear choices reset_sample initial whole Initialize Domain before records Past Reset.
     have[Page Mis]:=IMCLegalNoExceptionWriterGates.IMCLegalNoExceptionWriterGates.actual_gates_clear choices reset_sample initial whole Initialize Domain before records Past Reset. exact(conj Trap(conj Page Mis)). }
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores]in IH,NoWrite,NoSTrap|-*.
   move=>k delay.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(DUTTValCSRBindings.DUTTValCSRBindings.target k delay)64 41545%num(DUTTValCSRBindings.DUTTValCSRBindings.decl_prefix k delay)(DUTTValCSRBindings.DUTTValCSRBindings.decl_suffix k delay)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(DUTTValCSRBindings.DUTTValCSRBindings.decl_split k delay)(DUTTValCSRBindings.DUTTValCSRBindings.decl_after k delay)(DUTTValCSRZeroStep.DUTTValCSRZeroStep.pending_frame k delay).
   rewrite Carry. exact(DUTTValCSRZeroStep.DUTTValCSRZeroStep.next_zero v0 k NoWrite NoSTrap(IH k false)delay).
Qed.
End DUTTValCSRIMCLegalStrictRun.
