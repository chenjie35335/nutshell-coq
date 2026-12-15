From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require MstatusIMCLegalNoExceptionDUTControls MstatusIMCLegalNoExceptionPairedRun LoadSynchronizedReceiptExecution IMCLegalNoExceptionExecutionDomain LoRunPrefixSamples.
Module MstatusIMCLegalNoExceptionLiveRun.
Theorem actual_live_equal choices inputs initial:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 IMCLegalNoExceptionExecutionDomain.IMCLegalNoExceptionExecutionDomain.domain choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) ->
 forall current records,LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 Store.acc 41901%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=Store.acc 9687%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)).
Proof.
 move=>Init Domain current records Execution.
 refine(MstatusIMCLegalNoExceptionPairedRun.MstatusIMCLegalNoExceptionPairedRun.paired_run choices _ initial _ Init Domain _ current records Execution).
 move=>point receipts Run Reset.
 exact(MstatusIMCLegalNoExceptionDUTControls.MstatusIMCLegalNoExceptionDUTControls.actual_quiet choices inputs initial point receipts Init Domain Run Reset).
Qed.
End MstatusIMCLegalNoExceptionLiveRun.
