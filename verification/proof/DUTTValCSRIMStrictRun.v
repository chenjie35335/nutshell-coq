From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel NutCoreStatic.
From NutProof Require Import IMNoExceptionWriterGates IMNoExceptionExecutionDomain DUTTValCSRZeroStep DUTTValCSRBindings IMNoExceptionTrapClear DUTPMPIMStrictRun CSRSoftwareWriteBaseZero FrontendIMInstructionDomain LoadSynchronizedReceiptExecution.
Module DUTTValCSRIMStrictRun.
Module B:=DUTTValCSRBindings.DUTTValCSRBindings.
Module Step:=DUTTValCSRZeroStep.DUTTValCSRZeroStep.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Local Opaque lo_module_0_stmts C.reg_ids C.type_env TE.vtyp.
Theorem actual_zero choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->forall current records,S.execution choices initial whole current records ->
 forall k delay,Store.acc(B.target k delay)(A.lane_store(P.actual choices current))=zeros 64.
Proof.
 move=>Initialize Domain current records Execution.
 induction Execution as[reset_inputs inputs states view Init Eval Prefix Trace0|before after records Past IH Link Eval].
 - move=>k delay. exact(Step.first_zero choices reset_inputs initial(F.Cycle 0)inputs states view k delay Init).
 - have Pair:=DUTPMPIMStrictRun.DUTPMPIMStrictRun.actual_nonwrite choices reset_sample initial whole Initialize(D.im_domain choices initial whole Domain)before records Past.
   have NoWrite:=CSRSoftwareWriteBaseZero.CSRSoftwareWriteBaseZero.actual_nonwrite_path(P.actual choices before)Pair.
   have NoSTrap:is_zero(Store.acc 41544%num(A.lane_store(P.actual choices before)))=true ->
    is_zero(Store.acc 42680%num(A.lane_store(P.actual choices before)))=true /\is_zero(Store.acc 43618%num(A.lane_store(P.actual choices before)))=true /\is_zero(Store.acc 43598%num(A.lane_store(P.actual choices before)))=true.
   { move=>Reset. have Trap:=IMNoExceptionTrapClear.IMNoExceptionTrapClear.actual_trap_clear choices reset_sample initial whole Initialize Domain before records Past Reset.
     have[Page Mis]:=IMNoExceptionWriterGates.IMNoExceptionWriterGates.actual_gates_clear choices reset_sample initial whole Initialize Domain before records Past Reset. exact(conj Trap(conj Page Mis)). }
   destruct Link as[cycle older i0 s0 i1 s1 tokens stores entry labels cache query output v0 v1 Actual Prefix Trace].
   cbn[P.point_of P.actual P.states P.cycle P.tokens P.stores]in IH,NoWrite,NoSTrap|-*.
   move=>k delay.
   have Carry:=A.lane_current_carry v1(B.target k delay)64 41545%num(B.decl_prefix k delay)(B.decl_suffix k delay)(V.view_state v0)(V.view_root v0)(B.decl_split k delay)(B.decl_after k delay)(Step.pending_frame k delay).
   rewrite Carry. exact(Step.next_zero v0 k NoWrite NoSTrap(IH k false)delay).
Qed.
End DUTTValCSRIMStrictRun.
Print Assumptions DUTTValCSRIMStrictRun.actual_zero.
