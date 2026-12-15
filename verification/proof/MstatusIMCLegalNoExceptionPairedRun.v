From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusIMCLegalNoExceptionClockAgreement MstatusOldStateHistory MstatusRetiming FrontendIMCLegalStrictJointRun IMCLegalNoExceptionActualPoint IMCLegalNoExceptionExecutionDomain LoadSynchronizedReceiptExecution.
Module MstatusIMCLegalNoExceptionPairedRun.
Definition dut_quiet store:=is_zero(Store.acc 42680%num store)=true /\is_zero(Store.acc 42818%num store)=true /\is_zero(Store.acc 42916%num store)=true /\is_zero(Store.acc 43018%num store)=true /\is_zero(Store.acc 43890%num store)=true /\is_zero(Store.acc 43946%num store)=true.
Local Opaque lo_module_0_stmts LoFormalCircuit.LoFormalCircuit.eval_module.
(* This internal induction consumes the DUT quiet controls proved by the
   matching whole-run adapter. The exported boundary remains IMC noexception. *)
Theorem paired_run choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->
 (forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 is_zero(Store.acc 41544%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->dut_quiet(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))) ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 Store.acc 41901%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Store.acc 9687%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Domain Controls current records Execution.
 induction Execution as[reset_inputs inputs states view Initialize Evaluate Prefix Trace0|before after records Past IH Link Eval].
 - cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual].
   have[DUT Ref]:=MstatusOldStateHistory.MstatusOldStateHistory.first_old_states_zero choices reset_inputs initial(LoFormalExpr.LoFormalExpr.Cycle 0)inputs states view Initialize.
   by rewrite DUT Ref.
 - have[_ RawIM]:=FrontendIMCLegalStrictJointRun.FrontendIMCLegalStrictJointRun.valid_imc_at_point choices reset_sample initial whole Init(IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.imc_domain choices initial whole Domain)before records Past.
   have NoExc:=IMCLegalNoExceptionActualPoint.IMCLegalNoExceptionActualPoint.reference_clear choices initial whole before records Domain Past.
   have Quiet:=Controls before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual]in IH,RawIM,NoExc,Quiet|-*.
   have Next:=MstatusIMCLegalNoExceptionClockAgreement.MstatusIMCLegalNoExceptionClockAgreement.next_live_equal v0 IH RawIM NoExc Quiet.
   have[DUT _]:=MstatusRetiming.MstatusRetiming.adjacent_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1.
   have Ref:=MstatusOldStateHistory.MstatusOldStateHistory.reference_adjacent_carry choices(LoFormalExpr.LoFormalExpr.Cycle k)(LoFormalExpr.LoFormalExpr.Cycle k.+1)older i0 s0 i1 s1 v0 v1.
   rewrite DUT Ref. exact Next.
Qed.
End MstatusIMCLegalNoExceptionPairedRun.
