From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel ActualRegisterLane.
From NutProof Require ReferenceTValCSRBindings ReferenceSTValCSRZeroStep FrontendIMStrictJointRun FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
From NutProof Require IMNoExceptionExecutionDomain IMNoExceptionActualPoint.
Module ReferenceSTValCSRIMStrictRun.
Module NE:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module At:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.
Module B:=ReferenceTValCSRBindings.ReferenceTValCSRBindings.
Module K:=DUTTValCSRBindings.DUTTValCSRBindings.
Module Step:=ReferenceSTValCSRZeroStep.ReferenceSTValCSRZeroStep.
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
 NE.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 Store.acc(B.reg K.STVal)(A.lane_store(P.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - exact(Step.first_zero choices reset_inputs initial(F.Cycle 0)inputs states view K.STVal Init).
 - have[_ RawIM]:=IM.valid_im_at_point choices reset_sample initial whole Initialize(NE.im_domain choices initial whole Domain)before records Past.
   have NoExc:=At.reference_clear choices initial whole before records Domain Past.
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[P.point_of P.actual]in IH,RawIM,NoExc|-*.
   have Next:=Step.next_zero v0 K.STVal ltac:(rewrite IH;exact(zeros_is_zero 64))RawIM NoExc Logic.eq_refl.
   have Carry:=A.lane_current_carry v1(B.reg K.STVal)64 8903%num(B.decl_prefix K.STVal)(B.decl_suffix K.STVal)(V.view_state v0)(V.view_root v0)(B.decl_split K.STVal)(B.decl_after K.STVal)(B.pending_frame K.STVal).
   by rewrite Carry Next.
Qed.
Theorem actual_output_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->NE.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 8902%num(A.lane_store(P.actual choices current)))=true ->
 Store.acc(B.output K.STVal)(A.lane_store(P.actual choices current))=zeros 64.
Proof.
 move=>Init Domain current records Execution Reset.
 have Current:=actual_zero choices reset_sample initial whole Init Domain current records Execution.
 have[_ RawIM]:=IM.valid_im_at_point choices reset_sample initial whole Init(NE.im_domain choices initial whole Domain)current records Execution.
 have NoExc:=At.reference_clear choices initial whole current records Domain Execution.
 exact(Step.output_zero(P.actual choices current)K.STVal ltac:(rewrite Current;exact(zeros_is_zero 64))RawIM NoExc Reset Logic.eq_refl).
Qed.
End ReferenceSTValCSRIMStrictRun.
Print Assumptions ReferenceSTValCSRIMStrictRun.actual_zero.
Print Assumptions ReferenceSTValCSRIMStrictRun.actual_output_zero.
