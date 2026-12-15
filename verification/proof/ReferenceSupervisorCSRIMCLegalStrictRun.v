From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require ReferenceSupervisorCSRBindings ReferenceSupervisorCSRIMCLegalZeroStep FrontendIMCLegalStrictJointRun FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
From NutProof Require ReferenceSoftwareCSRIMCLegalStrictRun.
Module ReferenceSupervisorCSRIMCLegalStrictRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall k,Store.acc(ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k Init).
 - have[_ RawIM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point choices reset_sample initial whole Initialize Domain before records Past.
   have DelegZero:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero choices reset_sample initial whole Initialize Domain before records Past DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
   have NoSTrap:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.delegation_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices before)DelegZero.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in IH,RawIM,NoSTrap|-*. move=>k.
   have Next:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.next_zero v0 k ltac:(rewrite(IH k);exact(zeros_is_zero 64))RawIM NoSTrap.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.reg k)64 8903%num(ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_prefix k)(ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_suffix k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_split k)(ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.decl_after k)(ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.pending_frame k).
   by rewrite Carry Next.
Qed.
Theorem actual_output_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMCLegalInstructionDomain.FrontendIMCLegalInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall k,Store.acc(ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution k.
 have Current:=actual_zero choices reset_sample initial whole Initialize Domain current records Execution k.
 have[_ RawIM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point choices reset_sample initial whole Initialize Domain current records Execution.
 have DelegZero:=ReferenceSoftwareCSRIMCLegalStrictRun.ReferenceSoftwareCSRIMCLegalStrictRun.actual_zero choices reset_sample initial whole Initialize Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
 have NoSTrap:=ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.delegation_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)DelegZero.
 exact(ReferenceSupervisorCSRIMCLegalZeroStep.ReferenceSupervisorCSRIMCLegalZeroStep.output_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)k ltac:(rewrite Current;exact(zeros_is_zero 64))RawIM NoSTrap).
Qed.
End ReferenceSupervisorCSRIMCLegalStrictRun.

