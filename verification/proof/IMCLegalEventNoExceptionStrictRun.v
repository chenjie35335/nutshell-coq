From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMEventEnableObservation DUTEventValidIMCLegalNoException IMCLegalNoExceptionActualPoint IMCLegalNoExceptionExecutionDomain ReferenceEventLocalEffects LoadSynchronizedReceiptExecution.
Module IMCLegalEventNoExceptionStrictRun.
Theorem original_at_point choices reset_sample initial whole:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial whole ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial whole current records ->
 forall row,IMEventEnableObservation.IMEventEnableObservation.original row choices(LoFormalExpr.LoFormalExpr.Cycle(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current))(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.states choices current).
Proof.
 move=>Init Domain current records Execution row.
 apply(IMEventEnableObservation.IMEventEnableObservation.original_if_reset_clear(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)row).
 - exact(DUTEventValidIMCLegalNoException.DUTEventValidIMCLegalNoException.report_zero choices reset_sample initial whole Init Domain current records Execution true).
 - move=>Reset.
   have Clear:=IMCLegalNoExceptionActualPoint.IMCLegalNoExceptionActualPoint.reference_clear choices initial whole current records Domain Execution.
   rewrite(ReferenceEventLocalEffects.ReferenceEventLocalEffects.actual_valid(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))/ReferenceEventLocalEffects.ReferenceEventLocalEffects.active.
   case Valid:(is_zero(Store.acc 9772%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))));first reflexivity.
   by rewrite(Clear Reset Valid).
Qed.
End IMCLegalEventNoExceptionStrictRun.
