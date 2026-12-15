From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require ReferenceSoftwareCSRBindings ReferenceSoftwareCSRZeroStep FrontendIMStrictJointRun FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
Module ReferenceSoftwareCSRIMStrictRun.











Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
Theorem actual_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall k,Store.acc(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.reg k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(ReferenceSoftwareCSRZeroStep.ReferenceSoftwareCSRZeroStep.first_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view k Init).
 - have[_ RawIM]:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.valid_im_at_point choices reset_sample initial whole Initialize Domain before records Past.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in IH,RawIM|-*. move=>k.
   have Next:=ReferenceSoftwareCSRZeroStep.ReferenceSoftwareCSRZeroStep.next_zero v0 k ltac:(rewrite(IH k);exact(zeros_is_zero 64))RawIM.
   have Carry:=ActualRegisterLane.ActualRegisterLane.lane_current_carry v1(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.reg k)64 8903%num(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.decl_prefix k)(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.decl_suffix k)(ActualFlatEdgeView.ActualFlatEdgeView.view_state v0)(ActualFlatEdgeView.ActualFlatEdgeView.view_root v0)(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.decl_split k)(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.decl_after k)(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.pending_frame k).
   by rewrite Carry Next.
Qed.
Theorem actual_output_zero choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 FrontendIMInstructionDomain.FrontendIMInstructionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall k,Store.acc(ReferenceSoftwareCSRBindings.ReferenceSoftwareCSRBindings.output k)(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution k.
 have Current:=actual_zero choices reset_sample initial whole Initialize Domain current records Execution k.
 have[_ RawIM]:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.valid_im_at_point choices reset_sample initial whole Initialize Domain current records Execution.
 exact(ReferenceSoftwareCSRZeroStep.ReferenceSoftwareCSRZeroStep.output_zero(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)k ltac:(rewrite Current;exact(zeros_is_zero 64))RawIM).
Qed.
End ReferenceSoftwareCSRIMStrictRun.
Print Assumptions ReferenceSoftwareCSRIMStrictRun.actual_zero.
Print Assumptions ReferenceSoftwareCSRIMStrictRun.actual_output_zero.
