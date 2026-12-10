From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require ReferenceSupervisorCSRBindings ReferenceSupervisorCSRZeroStep FrontendIMStrictJointRun FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
From NutProof Require ReferenceSoftwareCSRIMStrictRun.
Module ReferenceSupervisorCSRIMStrictRun.
Module B:=ReferenceSupervisorCSRBindings.ReferenceSupervisorCSRBindings.
Module Step:=ReferenceSupervisorCSRZeroStep.ReferenceSupervisorCSRZeroStep.
Module IM:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.
Module D:=FrontendIMInstructionDomain.FrontendIMInstructionDomain.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Local Opaque lo_module_0_stmts R.eval_module.
Theorem actual_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 forall k,Store.acc(B.reg k)(A.lane_store(P.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k. exact(Step.first_zero choices reset_inputs initial(F.Cycle 0)inputs states view k Init).
 - have[_ RawIM]:=IM.valid_im_at_point choices reset_sample initial whole Initialize Domain before records Past.
   have DelegZero:=ReferenceSoftwareCSRIMStrictRun.ReferenceSoftwareCSRIMStrictRun.actual_zero choices reset_sample initial whole Initialize Domain before records Past DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
   have NoSTrap:=Step.delegation_zero(P.actual choices before)DelegZero.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[P.point_of P.actual]in IH,RawIM,NoSTrap|-*. move=>k.
   have Next:=Step.next_zero v0 k ltac:(rewrite(IH k);exact(zeros_is_zero 64))RawIM NoSTrap.
   have Carry:=A.lane_current_carry v1(B.reg k)64 8903%num(B.decl_prefix k)(B.decl_suffix k)(V.view_state v0)(V.view_root v0)(B.decl_split k)(B.decl_after k)(B.pending_frame k).
   by rewrite Carry Next.
Qed.
Theorem actual_output_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 forall k,Store.acc(B.output k)(A.lane_store(P.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution k.
 have Current:=actual_zero choices reset_sample initial whole Initialize Domain current records Execution k.
 have[_ RawIM]:=IM.valid_im_at_point choices reset_sample initial whole Initialize Domain current records Execution.
 have DelegZero:=ReferenceSoftwareCSRIMStrictRun.ReferenceSoftwareCSRIMStrictRun.actual_zero choices reset_sample initial whole Initialize Domain current records Execution DUTSoftwareCSRBindings.DUTSoftwareCSRBindings.MEDeleg.
 have NoSTrap:=Step.delegation_zero(P.actual choices current)DelegZero.
 exact(Step.output_zero(P.actual choices current)k ltac:(rewrite Current;exact(zeros_is_zero 64))RawIM NoSTrap).
Qed.
End ReferenceSupervisorCSRIMStrictRun.
Print Assumptions ReferenceSupervisorCSRIMStrictRun.actual_zero.
Print Assumptions ReferenceSupervisorCSRIMStrictRun.actual_output_zero.
