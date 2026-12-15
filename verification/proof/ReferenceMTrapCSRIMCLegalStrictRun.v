From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require ReferenceMTrapCSRBindings ReferenceMTrapCSRIMCLegalZeroStep FrontendIMCLegalStrictJointRun FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
From NutProof Require IMCLegalNoExceptionExecutionDomain IMCLegalNoExceptionActualPoint.
Module ReferenceMTrapCSRIMCLegalStrictRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall k,Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(ReferenceMTrapCSRIMCLegalZeroStep.ReferenceMTrapCSRIMCLegalZeroStep.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k Init).
 - have[_ RawIM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point choices reset_sample initial whole Initialize(IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.imc_domain choices initial whole Domain)before records Past.
   have NoExc:=IMCLegalNoExceptionActualPoint.IMCLegalNoExceptionActualPoint.reference_clear choices initial whole before records Domain Past.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in IH,RawIM,NoExc|-*. move=>k.
   have Next:=ReferenceMTrapCSRIMCLegalZeroStep.ReferenceMTrapCSRIMCLegalZeroStep.next_zero v0 k ltac:(rewrite(IH k);exact(zeros_is_zero 64))RawIM NoExc.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.reg k)64 8903%num(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_prefix k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_suffix k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_split k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.decl_after k)(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.pending_frame k).
   by rewrite Carry Next.
Qed.
Theorem actual_output_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 forall k,Store.acc(ReferenceMTrapCSRBindings.ReferenceMTrapCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Init Domain current records Execution Reset k.
 have Current:=actual_zero choices reset_sample initial whole Init Domain current records Execution k.
 have[_ RawIM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point choices reset_sample initial whole Init(IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.imc_domain choices initial whole Domain)current records Execution.
 have NoExc:=IMCLegalNoExceptionActualPoint.IMCLegalNoExceptionActualPoint.reference_clear choices initial whole current records Domain Execution.
 exact(ReferenceMTrapCSRIMCLegalZeroStep.ReferenceMTrapCSRIMCLegalZeroStep.output_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)k ltac:(rewrite Current;exact(zeros_is_zero 64))RawIM NoExc Reset).
Qed.
End ReferenceMTrapCSRIMCLegalStrictRun.

