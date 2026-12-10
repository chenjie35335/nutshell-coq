From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusNoExceptionClockAgreement MstatusOldStateHistory MstatusRetiming FrontendIMStrictJointRun IMNoExceptionActualPoint IMNoExceptionExecutionDomain LoadSynchronizedReceiptExecution.
Module MstatusNoExceptionPairedRun.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module V:=ActualFlatEdgeView.ActualFlatEdgeView.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module IM:=FrontendIMStrictJointRun.FrontendIMStrictJointRun.
Definition dut_quiet store:=is_zero(Store.acc 42680%num store)=true /\is_zero(Store.acc 42818%num store)=true /\is_zero(Store.acc 42916%num store)=true /\is_zero(Store.acc 43018%num store)=true /\is_zero(Store.acc 43890%num store)=true /\is_zero(Store.acc 43946%num store)=true.
Local Opaque lo_module_0_stmts R.eval_module.
(* This internal induction isolates the unfinished decoder-to-return-control
   lemma. It is not an exported original-assertion acceptance boundary. *)
Theorem paired_run choices reset_sample initial whole:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::]reset_sample true=Some initial ->D.domain choices initial whole ->
 (forall current records,S.execution choices initial whole current records ->
 is_zero(Store.acc 41544%num(A.lane_store(P.actual choices current)))=true ->dut_quiet(A.lane_store(P.actual choices current))) ->
 forall current records,S.execution choices initial whole current records ->
 Store.acc 41901%num(A.lane_store(P.actual choices current))=Store.acc 9687%num(A.lane_store(P.actual choices current)).
Proof.
 move=>Init Domain Controls current records Execution.
 induction Execution as[reset_inputs inputs states view Initialize Evaluate Prefix Trace0|before after records Past IH Link Eval].
 - cbn[P.point_of P.actual].
   have[DUT Ref]:=MstatusOldStateHistory.MstatusOldStateHistory.first_old_states_zero choices reset_inputs initial(F.Cycle 0)inputs states view Initialize.
   by rewrite DUT Ref.
 - have[_ RawIM]:=IM.valid_im_at_point choices reset_sample initial whole Init(D.im_domain choices initial whole Domain)before records Past.
   have NoExc:=IMNoExceptionActualPoint.IMNoExceptionActualPoint.reference_clear choices initial whole before records Domain Past.
   have Quiet:=Controls before records Past.
   destruct Link as[k older i0 s0 i1 s1 tokens stores captured labels cache query output v0 v1 Actual Prefix History].
   cbn[P.point_of P.actual]in IH,RawIM,NoExc,Quiet|-*.
   have Next:=MstatusNoExceptionClockAgreement.MstatusNoExceptionClockAgreement.next_live_equal v0 IH RawIM NoExc Quiet.
   have[DUT _]:=MstatusRetiming.MstatusRetiming.adjacent_carry choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1.
   have Ref:=MstatusOldStateHistory.MstatusOldStateHistory.reference_adjacent_carry choices(F.Cycle k)(F.Cycle k.+1)older i0 s0 i1 s1 v0 v1.
   rewrite DUT Ref. exact Next.
Qed.
End MstatusNoExceptionPairedRun.
Print Assumptions MstatusNoExceptionPairedRun.paired_run.
