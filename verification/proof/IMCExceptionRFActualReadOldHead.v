From NutProof Require IMCExceptionFinalOldHead IMCExceptionMemoryBranch IMCExceptionMemoryOwner.

From Coq Require Import List ZArith.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq ssrfun.
From simplssrlib Require Import Var Store.
From nbits Require Import NBits.
From firrtl Require Import Env_with_implicit_widths Firrtl_with_implicit_widths LoCircuit LoFormalExpr LoFormalVerification LoFormalCircuit.
From NutProof Require Import NutCoreModel.
From NutProof Require ReferenceLoadValidView EffectiveWriteIntent ReferenceIMLoadNoExceptionReadValid MemoryReadEnableFromActualValid IMNoExceptionActualPoint ActualReferenceReset LoadSynchronizedReceiptExecution.
Module IMCExceptionRFActualReadOldHead.
Lemma actual_point choices(current:EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point choices):
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.point_of(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)=current.
Proof. destruct current;reflexivity. Qed.
Theorem actual_old_head choices inputs initial current records:
 LoFormalCircuit.LoFormalCircuit.eval_module choices LoFormalExpr.LoFormalExpr.Initial 1[::lo_module_0]0%num[::][::](head(LoCircuit.LoCircuit.zero_sample lo_module_0_ports)(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs))true=Some initial ->
 lo_assumptions_along choices inputs ->IMCExceptionMemoryOwner.IMCExceptionMemoryOwner.context_at choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs) (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current) (ActualRegisterLane.ActualRegisterLane.lane_store (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)) ->
 LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records ->
 is_zero(Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=false ->is_zero(Store.acc 1297%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)))=true ->
 exists owner issue captured old,
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.link MemoryQueueControlEdge.MemoryQueueControlEdge.LoadQueue choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)old current /\
 EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices old=[::Some captured] /\EXMemoryReportJointHistory.EXMemoryReportJointHistory.capture_token captured=Some owner /\EXWBCheckerTokenStep.EXWBCheckerTokenStep.checker_token(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)=Some owner /\EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current owner=Some issue.
Proof.
 move=>Init Along Domain Execution ReadValid Reset.
 have[_[Width _]]:=ReferenceLoadValidView.ReferenceLoadValidView.field_8781(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current).
 have[bit Word]:=EffectiveWriteIntent.EffectiveWriteIntent.width_one_bit _ Width.
 have ReadWord:Store.acc 8781%num(ActualRegisterLane.ActualRegisterLane.lane_store(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current))=[::true].
 { rewrite Word in ReadValid|-*. destruct bit;first reflexivity. discriminate ReadValid. }
 have Enabled:=MemoryReadEnableFromActualValid.MemoryReadEnableFromActualValid.enabled(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)ReadWord Reset.
 have Actual:=LoadSynchronizedReceiptExecution.LoadSynchronizedReceiptExecution.actual_execution choices initial(LoRunPrefixSamples.LoRunPrefixSamples.samples inputs)current records Execution.
 have [Legal [Startup [Prior Branch]]]:=Domain.
 have Quiet:=IMCExceptionMemoryBranch.IMCExceptionMemoryBranch.read (EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current) Branch Enabled.
 have Result:=IMCExceptionFinalOldHead.IMCExceptionFinalOldHead.read_enabled_old_head(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cycle choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.actual choices current)inputs initial(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.tokens choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.stores choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.entry choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.labels choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.cache choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.query choices current)(EXMemoryReportExecutionAncestor.EXMemoryReportExecutionAncestor.output choices current)Init Along Legal Startup Prior Quiet Actual Enabled.
 rewrite actual_point in Result. exact Result.
Qed.
End IMCExceptionRFActualReadOldHead.
