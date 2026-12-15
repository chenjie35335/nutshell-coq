From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require ReferenceTValCSRBindings ReferenceSTValCSRIMCLegalZeroStep FrontendIMCLegalStrictJointRun FrontendIMCLegalInstructionDomain LoadSynchronizedReceiptExecution.
From NutProof Require IMCLegalNoExceptionExecutionDomain IMCLegalNoExceptionActualPoint.
Module ReferenceSTValCSRIMCLegalStrictRun.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg DUTTValCSRBindings.DUTTValCSRBindings.STVal)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exact(ReferenceSTValCSRIMCLegalZeroStep.ReferenceSTValCSRIMCLegalZeroStep.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view DUTTValCSRBindings.DUTTValCSRBindings.STVal Init).
 - have[_ RawIM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point choices reset_sample initial whole Initialize(IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.imc_domain choices initial whole Domain)before records Past.
   have NoExc:=IMCLegalNoExceptionActualPoint.IMCLegalNoExceptionActualPoint.reference_clear choices initial whole before records Domain Past.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in IH,RawIM,NoExc|-*.
   have Next:=ReferenceSTValCSRIMCLegalZeroStep.ReferenceSTValCSRIMCLegalZeroStep.next_zero v0 DUTTValCSRBindings.DUTTValCSRBindings.STVal ltac:(rewrite IH;exact(zeros_is_zero 64))RawIM NoExc Logic.eq_refl.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(ReferenceTValCSRBindings.ReferenceTValCSRBindings.reg DUTTValCSRBindings.DUTTValCSRBindings.STVal)64 8903%num(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_prefix DUTTValCSRBindings.DUTTValCSRBindings.STVal)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_suffix DUTTValCSRBindings.DUTTValCSRBindings.STVal)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_split DUTTValCSRBindings.DUTTValCSRBindings.STVal)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.decl_after DUTTValCSRBindings.DUTTValCSRBindings.STVal)(ReferenceTValCSRBindings.ReferenceTValCSRBindings.pending_frame DUTTValCSRBindings.DUTTValCSRBindings.STVal).
   by rewrite Carry Next.
Qed.
Theorem actual_output_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 8902%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 Store.acc(ReferenceTValCSRBindings.ReferenceTValCSRBindings.output DUTTValCSRBindings.DUTTValCSRBindings.STVal)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Init Domain current records Execution Reset.
 have Current:=actual_zero choices reset_sample initial whole Init Domain current records Execution.
 have[_ RawIM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point choices reset_sample initial whole Init(IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.imc_domain choices initial whole Domain)current records Execution.
 have NoExc:=IMCLegalNoExceptionActualPoint.IMCLegalNoExceptionActualPoint.reference_clear choices initial whole current records Domain Execution.
 exact(ReferenceSTValCSRIMCLegalZeroStep.ReferenceSTValCSRIMCLegalZeroStep.output_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)DUTTValCSRBindings.DUTTValCSRBindings.STVal ltac:(rewrite Current;exact(zeros_is_zero 64))RawIM NoExc Reset Logic.eq_refl).
Qed.
End ReferenceSTValCSRIMCLegalStrictRun.

