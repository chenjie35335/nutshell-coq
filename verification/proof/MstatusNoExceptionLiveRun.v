From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusNoExceptionDUTControls MstatusNoExceptionPairedRun LoadSynchronizedReceiptExecution IMNoExceptionExecutionDomain LoRunPrefixSamples.
Module MstatusNoExceptionLiveRun.
Module S:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.
Module P:=EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.
Module D:=IMNoExceptionExecutionDomain.IMNoExceptionExecutionDomain.
Module A:=ActualRegisterLane.ActualRegisterLane.
Module C:=LoCircuit.LoCircuit.
Module R:=LoFormalCircuit.LoFormalCircuit.
Module F:=LoFormalExpr.LoFormalExpr.
Theorem actual_live_equal choices inputs initial:
 R.eval_module choices F.Initial 1[::lo_module_0]0%num[::][::](head(C.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 D.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 forall current records,S.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 Store.acc 41901%num(A.lane_store(P.actual choices current))=Store.acc 9687%num(A.lane_store(P.actual choices current)).
Proof.
 move=>Init Domain current records Execution.
 refine(MstatusNoExceptionPairedRun.MstatusNoExceptionPairedRun.paired_run choices _ initial _ Init Domain _ current records Execution).
 move=>point receipts Run Reset.
 exact(MstatusNoExceptionDUTControls.MstatusNoExceptionDUTControls.actual_quiet choices inputs initial point receipts Init Domain Run Reset).
Qed.
End MstatusNoExceptionLiveRun.
Print Assumptions MstatusNoExceptionLiveRun.actual_live_equal.
