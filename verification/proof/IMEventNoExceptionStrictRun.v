From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require IMEventEnableObservation DUTEventValidNoException IMNoExceptionActualPoint IMNoExceptionExecutionDomain ReferenceEventLocalEffects LoadSynchronizedReceiptExecution.
Module IMEventNoExceptionStrictRun.
Module O:=IMEventEnableObservation.IMEventEnableObservation.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Theorem original_at_point choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->
 D.domain choices initial whole ->
 forall current records,S.execution choices initial whole current records ->
 forall row,O.original row choices(F.Cycle(P.cycle choices current))(P.states choices current).
Proof.
 move=>Init Domain current records Execution row.
 apply(O.original_if_reset_clear(P.actual choices current)row).
 - exact(DUTEventValidNoException.DUTEventValidNoException.report_zero choices reset_sample initial whole Init Domain current records Execution true).
 - move=>Reset.
   have Clear:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reference_clear choices initial whole current records Domain Execution.
   rewrite(ReferenceEventLocalEffects.ReferenceEventLocalEffects.actual_valid(P.actual choices current))/ReferenceEventLocalEffects.ReferenceEventLocalEffects.active.
   case Valid:(is_zero(Store.acc 9772%num(A.lane_store(P.actual choices current))));first reflexivity.
   by rewrite(Clear Reset Valid).
Qed.
End IMEventNoExceptionStrictRun.
Print Assumptions IMEventNoExceptionStrictRun.original_at_point.
